package guard

import "container/heap"

// infBudget 表示“不限预算”的哨兵；达到该量级的阶段不再累计已花费。
const infBudget = 1 << 29

// Plan 是一条完整变更序列：按阶段分组的翻转列表，外加总代价。
// Fallbacks 以“翻转失败的开关 id”为键，给出同一平价的替代方案
// （从旧档重新出发、总代价相等的完整序列）。
type Plan struct {
	TotalCost int              `json:"totalCost"`
	Stages    [][]string       `json:"stages,omitempty"`
	Fallbacks map[string]*Plan `json:"fallbacks,omitempty"`
}

// step 是搜索路径上的一步：flip >= 0 表示翻转某个开关，flip < 0 表示关闭当前阶段。
type step struct{ flip int }

type dijState struct {
	mask  uint64
	stage int
	spent int
}

type pqItem struct {
	st   dijState
	dist int
	seq  int
}

type pqImpl []pqItem

func (q pqImpl) Len() int { return len(q) }
func (q pqImpl) Less(i, j int) bool {
	if q[i].dist != q[j].dist {
		return q[i].dist < q[j].dist
	}
	return q[i].seq < q[j].seq
}
func (q pqImpl) Swap(i, j int)       { q[i], q[j] = q[j], q[i] }
func (q *pqImpl) Push(x interface{}) { *q = append(*q, x.(pqItem)) }
func (q *pqImpl) Pop() interface{} {
	old := *q
	n := len(old)
	it := old[n-1]
	*q = old[:n-1]
	return it
}

// dijkstra 在状态空间 (配置掩码, 阶段, 阶段内已花费) 上求最小代价路径。
// forbid 非空时对应开关被钉死在旧档取值（模拟故障开关）；useKeep 为真时
// 中间状态必须保持 MustKeep 防护的覆盖。budgets 为逐阶段预算。
func dijkstra(c *compiled, forbid []bool, budgets []int, useKeep bool) (int, []step, bool) {
	legal := c.legalStatic
	if useKeep {
		legal = c.legalTrans
	}
	type parent struct {
		prev dijState
		flip int
	}
	start := dijState{mask: c.initial}
	dist := map[dijState]int{start: 0}
	par := map[dijState]parent{}
	pq := &pqImpl{}
	heap.Push(pq, pqItem{st: start})
	seq := 1
	for pq.Len() > 0 {
		it := heap.Pop(pq).(pqItem)
		if it.dist > dist[it.st] {
			continue
		}
		if c.coversAll(it.st.mask) {
			var rev []step
			for s := it.st; ; {
				p, ok := par[s]
				if !ok {
					break
				}
				rev = append(rev, step{flip: p.flip})
				s = p.prev
			}
			steps := make([]step, len(rev))
			for i := range rev {
				steps[i] = rev[len(rev)-1-i]
			}
			return it.dist, steps, true
		}
		for i := 0; i < c.n; i++ {
			if forbid != nil && forbid[i] {
				continue
			}
			cost := c.costs[i]
			ns := it.st.spent
			if budgets[it.st.stage] < infBudget {
				if it.st.spent+cost > budgets[it.st.stage] {
					continue
				}
				ns = it.st.spent + cost
			} else {
				ns = 0
			}
			nm := it.st.mask ^ (uint64(1) << uint(i))
			if !legal(nm) {
				continue
			}
			nst := dijState{mask: nm, stage: it.st.stage, spent: ns}
			nd := it.dist + cost
			if od, ok := dist[nst]; !ok || nd < od {
				dist[nst] = nd
				par[nst] = parent{prev: it.st, flip: i}
				heap.Push(pq, pqItem{st: nst, dist: nd, seq: seq})
				seq++
			}
		}
		if it.st.stage+1 < len(budgets) {
			nst := dijState{mask: it.st.mask, stage: it.st.stage + 1}
			if _, ok := dist[nst]; !ok {
				dist[nst] = it.dist
				par[nst] = parent{prev: it.st, flip: -1}
				heap.Push(pq, pqItem{st: nst, dist: it.dist, seq: seq})
				seq++
			}
		}
	}
	return 0, nil, false
}

// buildPlan 把搜索路径整理成按阶段分组的翻转序列。
func buildPlan(c *compiled, cost int, steps []step) *Plan {
	pl := &Plan{TotalCost: cost}
	var cur []string
	for _, s := range steps {
		if s.flip < 0 {
			pl.Stages = append(pl.Stages, cur)
			cur = nil
			continue
		}
		cur = append(cur, c.ids[s.flip])
	}
	if len(cur) > 0 {
		pl.Stages = append(pl.Stages, cur)
	}
	for len(pl.Stages) > 0 && len(pl.Stages[len(pl.Stages)-1]) == 0 {
		pl.Stages = pl.Stages[:len(pl.Stages)-1]
	}
	return pl
}

// Solve 求从旧档到满足全部新要求配置的最小代价合法序列。
// 不可行时返回最小可独立复验的冲突证据（可用 VerifyEvidence 复核）。
func Solve(p *Problem) (*Plan, *Evidence, error) {
	c, err := compile(p)
	if err != nil {
		return nil, nil, err
	}
	cost, steps, ok := dijkstra(c, nil, c.budgets, true)
	if ok {
		return buildPlan(c, cost, steps), nil, nil
	}
	return nil, buildEvidence(c, nil), nil
}

// SolveWithFallbacks 在 Solve 之外，为 fallbackFor 中每个开关预计算
// “该开关故障钉死”时的替代方案；仅当代替方案与原方案同代价（平价）
// 时才挂到 Plan.Fallbacks 上。
func SolveWithFallbacks(p *Problem, fallbackFor []string) (*Plan, *Evidence, error) {
	plan, ev, err := Solve(p)
	if err != nil || ev != nil {
		return plan, ev, err
	}
	c, err := compile(p)
	if err != nil {
		return nil, nil, err
	}
	for _, id := range fallbackFor {
		idx, ok := c.index[id]
		if !ok {
			return nil, nil, errUnknownOption(id)
		}
		forbid := make([]bool, c.n)
		forbid[idx] = true
		cost, steps, ok := dijkstra(c, forbid, c.budgets, true)
		if !ok || cost != plan.TotalCost {
			continue // 无平价替代，不挂载
		}
		if plan.Fallbacks == nil {
			plan.Fallbacks = map[string]*Plan{}
		}
		plan.Fallbacks[id] = buildPlan(c, cost, steps)
	}
	return plan, nil, nil
}
