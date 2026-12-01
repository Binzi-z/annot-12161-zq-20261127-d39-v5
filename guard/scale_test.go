package guard

import (
	"encoding/json"
	"testing"
)

// 约束图应把合并后的大问题拆回原来的隔离分量。
func TestSplitComponents(t *testing.T) {
	cells := GenScale(7, 400)
	big := &Problem{Budgets: []int{1}}
	for _, cell := range cells {
		big.Options = append(big.Options, cell.Options...)
		big.Requires = append(big.Requires, cell.Requires...)
		big.Mutex = append(big.Mutex, cell.Mutex...)
		big.Protections = append(big.Protections, cell.Protections...)
		for id, v := range cell.Initial {
			big.Initial = mergeInitial(big.Initial, id, v)
		}
	}
	comps, err := SplitComponents(big)
	if err != nil {
		t.Fatal(err)
	}
	// 隔离性：每个图分量必须完整落在某一个生成 cell 内（分量是 cell 的细化），
	// 且全体分量恰好覆盖全部开关。
	owner := map[string]int{}
	for ci, cell := range cells {
		for _, o := range cell.Options {
			owner[o.ID] = ci
		}
	}
	seen := 0
	for i, comp := range comps {
		ci := -1
		for _, idx := range comp {
			id := big.Options[idx].ID
			if ci < 0 {
				ci = owner[id]
			} else if owner[id] != ci {
				t.Fatalf("分量 %d 跨越了 cell %d 与 %d", i, ci, owner[id])
			}
			seen++
		}
	}
	if seen != len(big.Options) {
		t.Fatalf("分量覆盖开关数 = %d，期望 %d", seen, len(big.Options))
	}
	// 至少存在一个多开关分量（拆分非平凡）
	maxSize := 0
	for _, comp := range comps {
		if len(comp) > maxSize {
			maxSize = len(comp)
		}
	}
	if maxSize < 2 {
		t.Fatalf("最大分量仅 %d 个开关，拆分过于琐碎", maxSize)
	}
	t.Logf("%d 个开关拆成 %d 个隔离分量（归属 %d 个生成 cell），最大分量 %d 个开关",
		len(big.Options), len(comps), len(cells), maxSize)
}

func mergeInitial(m map[string]bool, id string, v bool) map[string]bool {
	if m == nil {
		m = map[string]bool{}
	}
	m[id] = v
	return m
}

func TestGenScaleDeterministic(t *testing.T) {
	a, b := GenScale(42, 1000), GenScale(42, 1000)
	da, _ := json.Marshal(a)
	db, _ := json.Marshal(b)
	if string(da) != string(db) {
		t.Fatalf("相同种子应生成完全相同的输入")
	}
}

// 十万合成开关：单项预算更新只重解受影响分量，结果须与全量重解一致。
func TestScaleIncrementalMatchesFullResolve(t *testing.T) {
	cells := GenScale(20261202, 100000)
	total := 0
	for _, cell := range cells {
		total += len(cell.Options)
	}
	if total != 100000 {
		t.Fatalf("开关总数 = %d", total)
	}

	// 预扫描：找一个单阶段、正代价的可解分量作为预算更新对象
	probe := NewScaleSolver(cells)
	probe.SolveAll()
	target, targetCost := -1, 0
	for i, res := range probe.Results() {
		if res.Plan != nil && res.Plan.TotalCost >= 2 && len(cells[i].Budgets) == 1 {
			target, targetCost = i, res.Plan.TotalCost
			break
		}
	}
	if target < 0 {
		t.Fatal("未找到合适的预算更新对象")
	}

	// 制造预算短缺：该分量唯一预算项压到最小代价之下
	cells[target].Budgets[0] = targetCost - 1
	inc := NewScaleSolver(cells)
	inc.SolveAll()
	short := inc.Results()[target]
	if short.Evidence == nil || short.Evidence.Kind != "budget-shortfall" {
		t.Fatalf("目标分量应为 budget-shortfall，实际 %+v", short.Evidence)
	}

	// 单项预算更新：恢复该分量预算 → 只允许重解这一个分量
	reSolved := inc.UpdateBudget(target, 0, targetCost)
	if len(reSolved) != 1 || reSolved[0] != target {
		t.Fatalf("实际重解分量 = %v，期望仅 [%d]", reSolved, target)
	}
	if inc.SolveCount() != len(cells)+1 {
		t.Fatalf("实际求解分量次数 = %d，期望 %d（全量一次 + 增量一次）",
			inc.SolveCount(), len(cells)+1)
	}

	// 全量对照：从零重解所有分量
	full := NewScaleSolver(cells)
	full.SolveAll()
	got, _ := json.Marshal(inc.Results())
	want, _ := json.Marshal(full.Results())
	if string(got) != string(want) {
		t.Fatalf("增量结果与全量重解不一致")
	}
	// 被更新分量现在应有代价恰为 targetCost 的方案
	res := inc.Results()[target]
	if res.Plan == nil || res.Plan.TotalCost != targetCost {
		t.Fatalf("更新后目标分量结果 = %+v，期望代价 %d 的方案", res, targetCost)
	}

	// 统计分布，确认场景非平凡
	kinds := map[string]int{}
	for _, r := range full.Results() {
		if r.Plan != nil {
			kinds["plan"]++
		} else {
			kinds[r.Evidence.Kind]++
		}
	}
	t.Logf("分量 %d 个，结果分布 %v，重解分量仅 %v", len(cells), kinds, reSolved)
}
