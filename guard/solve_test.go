package guard

import (
	"testing"
)

// bruteForce 是测试内的独立对照实现：在 (掩码, 阶段, 已花费) 状态图上
// 做 Bellman-Ford 式松弛直到不动点，与 dijkstra 互不共享代码。
func bruteForce(c *compiled, budgets []int) (int, bool) {
	type st struct {
		mask  uint64
		stage int
		spent int
	}
	dist := map[st]int{{mask: c.initial}: 0}
	for changed := true; changed; {
		changed = false
		for s, d := range dist {
			for i := 0; i < c.n; i++ {
				cost := c.costs[i]
				ns := s.spent
				if budgets[s.stage] < infBudget {
					if s.spent+cost > budgets[s.stage] {
						continue
					}
					ns = s.spent + cost
				} else {
					ns = 0
				}
				nm := s.mask ^ (uint64(1) << uint(i))
				if !c.legalTrans(nm) {
					continue
				}
				key := st{nm, s.stage, ns}
				if od, ok := dist[key]; !ok || d+cost < od {
					dist[key] = d + cost
					changed = true
				}
			}
			if s.stage+1 < len(budgets) {
				key := st{s.mask, s.stage + 1, 0}
				if _, ok := dist[key]; !ok {
					dist[key] = d
					changed = true
				}
			}
		}
	}
	best, ok := -1, false
	for s, d := range dist {
		if c.coversAll(s.mask) && (!ok || d < best) {
			best, ok = d, true
		}
	}
	return best, ok
}

// replayPlan 逐步回放方案，校验每个中间状态合法且阶段预算不超限。
func replayPlan(t *testing.T, c *compiled, plan *Plan) {
	t.Helper()
	mask := c.initial
	for si, flips := range plan.Stages {
		if si >= len(c.budgets) {
			t.Fatalf("方案阶段数超出预算阶段数")
		}
		spent := 0
		for _, id := range flips {
			idx := c.index[id]
			spent += c.costs[idx]
			if spent > c.budgets[si] {
				t.Fatalf("阶段 %d 预算超限", si)
			}
			mask ^= uint64(1) << uint(idx)
			if !c.legalTrans(mask) {
				t.Fatalf("翻转 %s 后中间状态非法", id)
			}
		}
	}
	if !c.coversAll(mask) {
		t.Fatalf("方案结束未满足全部新要求")
	}
}

func mustCompile(t *testing.T, p *Problem) *compiled {
	t.Helper()
	c, err := compile(p)
	if err != nil {
		t.Fatal(err)
	}
	return c
}

// 防护 A 由互不相容的 x/y 覆盖：选最便宜的方案，且依赖先满足。
func TestMinCostPicksCheapestCover(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "x", Cost: 5}, {ID: "y", Cost: 2}, {ID: "w", Cost: 2}, {ID: "z", Cost: 1}},
		Requires: [][2]string{
			{"y", "w"}, // y 依赖 w：必须先开 w
		},
		Mutex: [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "A", Covers: []string{"x", "y"}},
			{Name: "B", Covers: []string{"z"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{100},
	}
	plan, ev, err := Solve(p)
	if err != nil || ev != nil {
		t.Fatalf("plan=%v ev=%v err=%v", plan, ev, err)
	}
	// y+w=4 < x=5，另加 z=1，总代价 5
	if plan.TotalCost != 5 {
		t.Fatalf("总代价 = %d，期望 5", plan.TotalCost)
	}
	replayPlan(t, mustCompile(t, p), plan)
	// w 必须先于 y 翻转
	pos := map[string]int{}
	flat := 0
	for _, st := range plan.Stages {
		for _, id := range st {
			pos[id] = flat
			flat++
		}
	}
	if pos["w"] > pos["y"] {
		t.Fatalf("依赖顺序错误: %v", plan.Stages)
	}
}

// MustKeep 防护的备选覆盖互不相容：不允许先关后开，构成不变式壁垒。
func TestInvariantBarrierEvidence(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "x", Cost: 1}, {ID: "y", Cost: 1}},
		Mutex:   [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "A", Covers: []string{"x", "y"}, MustKeep: true},
			{Name: "B", Covers: []string{"y"}},
		},
		Initial: map[string]bool{"x": true},
		Budgets: []int{10},
	}
	plan, ev, err := Solve(p)
	if err != nil {
		t.Fatal(err)
	}
	if plan != nil {
		t.Fatalf("不应可行: %+v", plan)
	}
	if ev.Kind != "invariant-barrier" {
		t.Fatalf("证据类型 = %s，期望 invariant-barrier", ev.Kind)
	}
	if len(ev.KeepProtections) != 1 || ev.KeepProtections[0] != "A" {
		t.Fatalf("证据未指认 MustKeep 防护 A: %v", ev.KeepProtections)
	}
	if err := VerifyEvidence(p, ev); err != nil {
		t.Fatalf("证据复验失败: %v", err)
	}
}

// 目标本身不可满足：给出删除极小的冲突核心。
func TestUnsatCoreEvidence(t *testing.T) {
	p := &Problem{
		Options:  []Option{{ID: "x", Cost: 1}, {ID: "y", Cost: 1}},
		Requires: [][2]string{{"x", "y"}},
		Mutex:    [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "P", Covers: []string{"x"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{10},
	}
	plan, ev, err := Solve(p)
	if err != nil {
		t.Fatal(err)
	}
	if plan != nil {
		t.Fatalf("不应可行: %+v", plan)
	}
	if ev.Kind != "unsat-core" {
		t.Fatalf("证据类型 = %s，期望 unsat-core", ev.Kind)
	}
	if len(ev.Core) != 3 {
		t.Fatalf("核心应含 3 条约束（依赖+互斥+防护），实际 %d: %v", len(ev.Core), ev.Core)
	}
	if err := VerifyEvidence(p, ev); err != nil {
		t.Fatalf("证据复验失败: %v", err)
	}
	// 负面对照：从核心删掉任意一条后，VerifyEvidence 应拒绝（核心可满足）
	for i := range ev.Core {
		bad := &Evidence{Kind: "unsat-core", Core: append(append([]Constraint{}, ev.Core[:i]...), ev.Core[i+1:]...)}
		if err := VerifyEvidence(p, bad); err == nil {
			t.Fatalf("删掉第 %d 条后的核心不应通过复验", i)
		}
	}
}

// 最小代价超过预算总和：budget-shortfall。
func TestBudgetShortfallEvidence(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "a", Cost: 3}, {ID: "b", Cost: 2}},
		Protections: []Protection{
			{Name: "P", Covers: []string{"a"}},
			{Name: "Q", Covers: []string{"b"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{4},
	}
	_, ev, err := Solve(p)
	if err != nil {
		t.Fatal(err)
	}
	if ev == nil || ev.Kind != "budget-shortfall" {
		t.Fatalf("证据 = %+v，期望 budget-shortfall", ev)
	}
	if ev.MinCost != 5 || ev.TotalBudget != 4 {
		t.Fatalf("证据数字错误: %+v", ev)
	}
	if err := VerifyEvidence(p, ev); err != nil {
		t.Fatalf("证据复验失败: %v", err)
	}
}

// 总预算够但阶段粒度放不下：stage-infeasible。
func TestStageInfeasibleEvidence(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "a", Cost: 2}, {ID: "b", Cost: 2}},
		Protections: []Protection{
			{Name: "P", Covers: []string{"a"}},
			{Name: "Q", Covers: []string{"b"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{3, 1},
	}
	_, ev, err := Solve(p)
	if err != nil {
		t.Fatal(err)
	}
	if ev == nil || ev.Kind != "stage-infeasible" {
		t.Fatalf("证据 = %+v，期望 stage-infeasible", ev)
	}
	if err := VerifyEvidence(p, ev); err != nil {
		t.Fatalf("证据复验失败: %v", err)
	}
}

// 分阶段打包：flips 代价 2,2,3，预算 [4,3] 应分成 [2,2] 与 [3] 两个阶段。
func TestStagedPacking(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "a", Cost: 2}, {ID: "b", Cost: 2}, {ID: "c", Cost: 3}},
		Protections: []Protection{
			{Name: "P", Covers: []string{"a"}},
			{Name: "Q", Covers: []string{"b"}},
			{Name: "R", Covers: []string{"c"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{4, 3},
	}
	plan, ev, err := Solve(p)
	if err != nil || ev != nil {
		t.Fatalf("plan=%v ev=%v err=%v", plan, ev, err)
	}
	if plan.TotalCost != 7 {
		t.Fatalf("总代价 = %d，期望 7", plan.TotalCost)
	}
	if len(plan.Stages) != 2 {
		t.Fatalf("应使用 2 个阶段: %v", plan.Stages)
	}
	replayPlan(t, mustCompile(t, p), plan)
}

// 小模型上 dijkstra 与独立 Bellman-Ford 对照实现逐实例比对，并回放校验。
func TestOptimalityAgainstBruteForce(t *testing.T) {
	cells := GenScale(99, 1600) // 约 250 个 4..8 开关的小分量
	checked, infeasible := 0, 0
	for _, cell := range cells {
		c, err := compile(cell)
		if err != nil {
			t.Fatal(err)
		}
		plan, ev, err := Solve(cell)
		if err != nil {
			t.Fatal(err)
		}
		want, ok := bruteForce(c, c.budgets)
		if ev != nil {
			if ok {
				t.Fatalf("分量不可解但对照给出代价 %d", want)
			}
			infeasible++
			continue
		}
		if !ok {
			t.Fatalf("分量可解但对照不可解")
		}
		if plan.TotalCost != want {
			t.Fatalf("代价 %d 与对照 %d 不符", plan.TotalCost, want)
		}
		replayPlan(t, c, plan)
		checked++
	}
	if checked == 0 {
		t.Fatalf("样本覆盖不足: 可解 %d 不可解 %d", checked, infeasible)
	}
	t.Logf("对照通过: 可解 %d，不可解 %d", checked, infeasible)
}

// 平价替代方案：x 故障时改走 y，总代价不变。
func TestEqualCostFallbackPlan(t *testing.T) {
	p := &Problem{
		Options: []Option{{ID: "x", Cost: 2}, {ID: "y", Cost: 2}, {ID: "z", Cost: 1}},
		Mutex:   [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "A", Covers: []string{"x", "y"}},
			{Name: "B", Covers: []string{"z"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{5},
	}
	plan, ev, err := SolveWithFallbacks(p, []string{"x", "z"})
	if err != nil || ev != nil {
		t.Fatalf("plan=%v ev=%v err=%v", plan, ev, err)
	}
	if plan.TotalCost != 3 {
		t.Fatalf("总代价 = %d，期望 3", plan.TotalCost)
	}
	fb := plan.Fallbacks["x"]
	if fb == nil {
		t.Fatalf("x 应有平价替代方案")
	}
	if fb.TotalCost != plan.TotalCost {
		t.Fatalf("替代方案代价 %d 与原方案 %d 不等", fb.TotalCost, plan.TotalCost)
	}
	// 替代方案不得使用 x，且必须覆盖 A（只能靠 y）
	c := mustCompile(t, p)
	replayPlan(t, c, fb)
	for _, st := range fb.Stages {
		for _, id := range st {
			if id == "x" {
				t.Fatalf("替代方案不应再翻转 x")
			}
		}
	}
	if plan.Fallbacks["z"] != nil {
		t.Fatalf("z 是 B 的唯一覆盖，不应存在平价替代")
	}
}
