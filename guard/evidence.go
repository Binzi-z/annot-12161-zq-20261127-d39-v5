package guard

import "fmt"

// Constraint 是冲突证据中引用的一条输入约束。
// Kind 为 require（A=>B）、mutex（A 与 B 互斥）或 protect（防护 A 必须被覆盖）。
type Constraint struct {
	Kind string `json:"kind"`
	A    string `json:"a"`
	B    string `json:"b,omitempty"`
}

// Evidence 是变更不可行时的最小冲突证据，可被 VerifyEvidence 独立复验：
//
//   - unsat-core:        新要求本身不可满足；Core 是删除极小的不可满足约束子集
//   - budget-shortfall:  目标可达，但最小代价 MinCost 超过各阶段预算总和
//   - stage-infeasible:  总预算够用，但逐阶段粒度/顺序下无法安排
//   - invariant-barrier: 若允许丢掉已生效的必需隔离项则可达，障碍恰是过渡不变式
//   - unreachable:       目标可满足，但合法中间状态图从旧档不可达
type Evidence struct {
	Kind            string       `json:"kind"`
	Core            []Constraint `json:"core,omitempty"`
	MinCost         int          `json:"minCost,omitempty"`
	TotalBudget     int          `json:"totalBudget,omitempty"`
	Budgets         []int        `json:"budgets,omitempty"`
	KeepProtections []string     `json:"keepProtections,omitempty"`
	Note            string       `json:"note,omitempty"`
}

// cConstraint 是编译态约束：require/mutex 用开关下标，protect 用防护下标。
type cConstraint struct {
	kind string
	a, b int
	p    int
}

func (c *compiled) allConstraints() []cConstraint {
	var cs []cConstraint
	for i := 0; i < c.n; i++ {
		for j := 0; j < c.n; j++ {
			if c.depBits[i]>>uint(j)&1 == 1 {
				cs = append(cs, cConstraint{kind: "require", a: i, b: j})
			}
		}
	}
	for _, m := range c.mutex {
		cs = append(cs, cConstraint{kind: "mutex", a: m[0], b: m[1]})
	}
	for pi := range c.cover {
		cs = append(cs, cConstraint{kind: "protect", p: pi})
	}
	return cs
}

// maskSatisfies 检查掩码是否满足给定约束子集。
func (c *compiled) maskSatisfies(mask uint64, cs []cConstraint) bool {
	for _, ct := range cs {
		switch ct.kind {
		case "require":
			if mask>>uint(ct.a)&1 == 1 && mask>>uint(ct.b)&1 == 0 {
				return false
			}
		case "mutex":
			if mask>>uint(ct.a)&1 == 1 && mask>>uint(ct.b)&1 == 1 {
				return false
			}
		case "protect":
			if mask&c.cover[ct.p] == 0 {
				return false
			}
		}
	}
	return true
}

// satisfiable 穷举全部配置（要求 n <= 20），判断约束子集是否可满足。
// forbid 非空时，被禁开关钉死在旧档取值。
func (c *compiled) satisfiable(cs []cConstraint, forbid []bool) bool {
	var pinnedMask, pinnedVal uint64
	for i := 0; i < c.n; i++ {
		if forbid != nil && forbid[i] {
			pinnedMask |= 1 << uint(i)
			if c.initial>>uint(i)&1 == 1 {
				pinnedVal |= 1 << uint(i)
			}
		}
	}
	for mask := uint64(0); mask < (uint64(1) << uint(c.n)); mask++ {
		if mask&pinnedMask != pinnedVal {
			continue
		}
		if c.maskSatisfies(mask, cs) {
			return true
		}
	}
	return false
}

// targetSatisfiable 判断是否存在满足全部静态约束与新要求的配置。
func (c *compiled) targetSatisfiable(forbid []bool) bool {
	return c.satisfiable(c.allConstraints(), forbid)
}

// minimalCore 用删除极小化求不可满足约束的极小子集：
// 逐一尝试删除，删后仍不可满足则真的删去。
func (c *compiled) minimalCore(forbid []bool) []cConstraint {
	core := c.allConstraints()
	i := 0
	for i < len(core) {
		trial := make([]cConstraint, 0, len(core)-1)
		trial = append(trial, core[:i]...)
		trial = append(trial, core[i+1:]...)
		if !c.satisfiable(trial, forbid) {
			core = trial
		} else {
			i++
		}
	}
	return core
}

func (c *compiled) toPublicConstraints(cs []cConstraint) []Constraint {
	out := make([]Constraint, 0, len(cs))
	for _, ct := range cs {
		switch ct.kind {
		case "require":
			out = append(out, Constraint{Kind: "require", A: c.ids[ct.a], B: c.ids[ct.b]})
		case "mutex":
			out = append(out, Constraint{Kind: "mutex", A: c.ids[ct.a], B: c.ids[ct.b]})
		case "protect":
			out = append(out, Constraint{Kind: "protect", A: c.protName[ct.p]})
		}
	}
	return out
}

func sumInts(xs []int) int {
	s := 0
	for _, x := range xs {
		s += x
	}
	return s
}

// buildEvidence 在分阶段搜索失败后，按“目标可满足性 → 过渡不变式 →
// 预算总量 → 阶段粒度”的次序定位最小冲突原因。
func buildEvidence(c *compiled, forbid []bool) *Evidence {
	total := sumInts(c.budgets)
	if c.n <= 20 && !c.targetSatisfiable(forbid) {
		return &Evidence{
			Kind: "unsat-core",
			Core: c.toPublicConstraints(c.minimalCore(forbid)),
			Note: "新要求本身不可满足；Core 为删除极小的冲突约束子集",
		}
	}
	costKeep, _, okKeep := dijkstra(c, forbid, []int{infBudget}, true)
	if !okKeep {
		if _, _, okNoKeep := dijkstra(c, forbid, []int{infBudget}, false); okNoKeep {
			var names []string
			for pi := range c.cover {
				if c.keep[pi] {
					names = append(names, c.protName[pi])
				}
			}
			return &Evidence{
				Kind:            "invariant-barrier",
				KeepProtections: names,
				Note:            "若允许过渡中丢掉已生效的必需隔离项则可达；障碍恰是过渡不变式",
			}
		}
		return &Evidence{
			Kind: "unreachable",
			Note: "目标配置可满足，但从旧档出发不存在经过合法中间状态的翻转路径",
		}
	}
	if costKeep > total {
		return &Evidence{
			Kind:        "budget-shortfall",
			MinCost:     costKeep,
			TotalBudget: total,
			Budgets:     append([]int(nil), c.budgets...),
			Note:        "最小变更代价超过各阶段预算总和",
		}
	}
	return &Evidence{
		Kind:        "stage-infeasible",
		MinCost:     costKeep,
		TotalBudget: total,
		Budgets:     append([]int(nil), c.budgets...),
		Note:        "总预算够用，但逐阶段粒度与顺序约束下无法安排",
	}
}

// VerifyEvidence 独立复验冲突证据：只依据问题输入与证据本身重新推导，
// 不信赖求解器的中间结论。全部核对通过返回 nil，否则返回不符之处。
func VerifyEvidence(p *Problem, e *Evidence) error {
	c, err := compile(p)
	if err != nil {
		return err
	}
	if e == nil {
		return fmt.Errorf("证据为空")
	}
	total := sumInts(c.budgets)
	switch e.Kind {
	case "unsat-core":
		if c.n > 20 {
			return fmt.Errorf("开关数 %d 过大，无法穷举复验", c.n)
		}
		var cs []cConstraint
		for _, pc := range e.Core {
			ct, err := c.locateConstraint(pc)
			if err != nil {
				return err
			}
			cs = append(cs, ct)
		}
		if c.satisfiable(cs, nil) {
			return fmt.Errorf("复验失败：证据核心实际可满足")
		}
		for i := range cs { // 极小性：删去任一条即应可满足
			trial := make([]cConstraint, 0, len(cs)-1)
			trial = append(trial, cs[:i]...)
			trial = append(trial, cs[i+1:]...)
			if !c.satisfiable(trial, nil) {
				return fmt.Errorf("复验失败：核心不是极小的，第 %d 条可删", i)
			}
		}
		return nil
	case "budget-shortfall":
		cost, _, ok := dijkstra(c, nil, []int{infBudget}, true)
		if !ok {
			return fmt.Errorf("复验失败：不限预算时目标也不可达，证据类型不符")
		}
		if cost != e.MinCost {
			return fmt.Errorf("复验失败：最小代价 %d 与证据 %d 不符", cost, e.MinCost)
		}
		if e.TotalBudget != total || e.MinCost <= e.TotalBudget {
			return fmt.Errorf("复验失败：预算数字不符（总预算 %d）", total)
		}
		return nil
	case "stage-infeasible":
		if _, _, ok := dijkstra(c, nil, c.budgets, true); ok {
			return fmt.Errorf("复验失败：分阶段搜索实际可行")
		}
		cost, _, ok := dijkstra(c, nil, []int{infBudget}, true)
		if !ok || cost != e.MinCost || cost > total || e.TotalBudget != total {
			return fmt.Errorf("复验失败：与不限预算最小代价或总预算不符")
		}
		return nil
	case "invariant-barrier":
		if len(e.KeepProtections) == 0 {
			return fmt.Errorf("复验失败：证据未列出任何 MustKeep 防护")
		}
		for _, name := range e.KeepProtections {
			found := false
			for pi := range c.protName {
				if c.protName[pi] == name && c.keep[pi] {
					found = true
				}
			}
			if !found {
				return fmt.Errorf("复验失败：%s 不是 MustKeep 防护", name)
			}
		}
		if _, _, ok := dijkstra(c, nil, []int{infBudget}, true); ok {
			return fmt.Errorf("复验失败：保持过渡不变式时目标实际可达")
		}
		if _, _, ok := dijkstra(c, nil, []int{infBudget}, false); !ok {
			return fmt.Errorf("复验失败：去掉过渡不变式后也不可达，证据类型不符")
		}
		return nil
	case "unreachable":
		if c.n > 20 {
			return fmt.Errorf("开关数 %d 过大，无法穷举复验", c.n)
		}
		if !c.targetSatisfiable(nil) {
			return fmt.Errorf("复验失败：目标本身不可满足，证据类型不符")
		}
		if _, _, ok := dijkstra(c, nil, []int{infBudget}, false); ok {
			return fmt.Errorf("复验失败：放宽过渡不变式后目标可达，证据类型不符")
		}
		return nil
	}
	return fmt.Errorf("未知证据类型: %s", e.Kind)
}

// locateConstraint 把证据中的约束对应回问题输入，防止证据虚构约束。
func (c *compiled) locateConstraint(pc Constraint) (cConstraint, error) {
	switch pc.Kind {
	case "require", "mutex":
		a, okA := c.index[pc.A]
		b, okB := c.index[pc.B]
		if !okA || !okB {
			return cConstraint{}, fmt.Errorf("复验失败：约束引用未知开关 %v", pc)
		}
		if pc.Kind == "require" {
			if c.depBits[a]>>uint(b)&1 == 1 {
				return cConstraint{kind: "require", a: a, b: b}, nil
			}
		} else {
			for _, m := range c.mutex {
				if (m[0] == a && m[1] == b) || (m[0] == b && m[1] == a) {
					return cConstraint{kind: "mutex", a: m[0], b: m[1]}, nil
				}
			}
		}
		return cConstraint{}, fmt.Errorf("复验失败：输入中不存在约束 %v", pc)
	case "protect":
		for pi := range c.protName {
			if c.protName[pi] == pc.A {
				return cConstraint{kind: "protect", p: pi}, nil
			}
		}
		return cConstraint{}, fmt.Errorf("复验失败：未知防护 %s", pc.A)
	}
	return cConstraint{}, fmt.Errorf("复验失败：未知约束类型 %s", pc.Kind)
}
