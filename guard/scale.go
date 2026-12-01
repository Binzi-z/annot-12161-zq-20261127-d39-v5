package guard

import (
	"fmt"
	"math/rand"
)

// SplitComponents 按约束图把开关划分为互不相连的隔离分量：
// 依赖、互斥、同一防护的各备选覆盖都会把两个开关连进同一分量。
// 返回的分量按最小下标排序，分量内部下标升序，结果确定。
// 只依赖约束图结构，不受位掩码宽度限制，可用于十万级开关。
func SplitComponents(p *Problem) ([][]int, error) {
	n := len(p.Options)
	if n == 0 {
		return nil, fmt.Errorf("至少需要一个开关")
	}
	index := make(map[string]int, n)
	for i, o := range p.Options {
		if _, dup := index[o.ID]; dup {
			return nil, fmt.Errorf("开关 id 重复: %s", o.ID)
		}
		index[o.ID] = i
	}
	parent := make([]int, n)
	for i := range parent {
		parent[i] = i
	}
	var find func(int) int
	find = func(x int) int {
		for parent[x] != x {
			parent[x] = parent[parent[x]]
			x = parent[x]
		}
		return x
	}
	union := func(a, b int) {
		ra, rb := find(a), find(b)
		if ra != rb {
			parent[ra] = rb
		}
	}
	link := func(a, b string) error {
		ia, okA := index[a]
		ib, okB := index[b]
		if !okA || !okB {
			return fmt.Errorf("约束引用了未知开关: %s, %s", a, b)
		}
		union(ia, ib)
		return nil
	}
	for _, r := range p.Requires {
		if err := link(r[0], r[1]); err != nil {
			return nil, err
		}
	}
	for _, m := range p.Mutex {
		if err := link(m[0], m[1]); err != nil {
			return nil, err
		}
	}
	for _, pr := range p.Protections {
		for k := 1; k < len(pr.Covers); k++ {
			if err := link(pr.Covers[0], pr.Covers[k]); err != nil {
				return nil, err
			}
		}
	}
	groups := map[int][]int{}
	for i := 0; i < n; i++ {
		r := find(i)
		groups[r] = append(groups[r], i)
	}
	var roots []int
	for r := range groups {
		roots = append(roots, r)
	}
	// 按分量最小下标排序，保证确定性
	for i := 0; i < len(roots); i++ {
		for j := i + 1; j < len(roots); j++ {
			if groups[roots[j]][0] < groups[roots[i]][0] {
				roots[i], roots[j] = roots[j], roots[i]
			}
		}
	}
	out := make([][]int, 0, len(roots))
	for _, r := range roots {
		out = append(out, groups[r])
	}
	return out, nil
}

// GenScale 生成 totalOptions 个合成开关，划分为一批隔离分量（每个分量是
// 一个独立的 *Problem，含自己的阶段预算）。生成完全由 seed 决定。
// 约束只落在分量内部，因此分量之间互不影响，可独立求解。
func GenScale(seed int64, totalOptions int) []*Problem {
	r := rand.New(rand.NewSource(seed))
	var cells []*Problem
	done := 0
	for done < totalOptions {
		n := 4 + r.Intn(5) // 每分量 4..8 个开关
		if rem := totalOptions - done; rem < n {
			n = rem
		}
		cells = append(cells, genCell(r, len(cells), n))
		done += n
	}
	return cells
}

func genCell(r *rand.Rand, ci, n int) *Problem {
	ids := make([]string, n)
	for i := range ids {
		ids[i] = fmt.Sprintf("c%05d_o%d", ci, i)
	}
	p := &Problem{}
	for i := 0; i < n; i++ {
		p.Options = append(p.Options, Option{ID: ids[i], Cost: 1 + r.Intn(3)})
	}
	for i := 1; i < n; i++ { // 依赖只指向下标更小的开关，保证无环
		if r.Float64() < 0.25 {
			p.Requires = append(p.Requires, [2]string{ids[i], ids[r.Intn(i)]})
		}
	}
	for k := 0; k < r.Intn(3); k++ {
		a, b := r.Intn(n), r.Intn(n)
		if a != b {
			p.Mutex = append(p.Mutex, [2]string{ids[a], ids[b]})
		}
	}
	if r.Float64() < 0.8 && n >= 1 {
		coverN := 1
		if n >= 2 && r.Float64() < 0.5 {
			coverN = 2
		}
		perm := r.Perm(n)
		covers := make([]string, 0, coverN)
		for k := 0; k < coverN; k++ {
			covers = append(covers, ids[perm[k]])
		}
		if coverN == 2 {
			// 同一防护的多个备选覆盖互不相容
			p.Mutex = append(p.Mutex, [2]string{covers[0], covers[1]})
		}
		p.Protections = append(p.Protections, Protection{
			Name:     fmt.Sprintf("c%05d_P", ci),
			Covers:   covers,
			MustKeep: r.Float64() < 0.5,
		})
	}
	stages := 1 + r.Intn(2)
	for s := 0; s < stages; s++ {
		p.Budgets = append(p.Budgets, 2+r.Intn(5))
	}
	// 旧档：从全关出发随机合法地打开一部分开关。
	// 编译时先清掉 MustKeep（旧档尚未构造，keep 校验留到构造完成后由生成逻辑保证）。
	chk := *p
	chk.Protections = make([]Protection, len(p.Protections))
	copy(chk.Protections, p.Protections)
	for i := range chk.Protections {
		chk.Protections[i].MustKeep = false
	}
	c, err := compile(&chk)
	if err != nil {
		panic(err) // 生成器自身构造的输入必然可编译
	}
	var mask uint64
	for _, i := range r.Perm(n) {
		if r.Float64() < 0.35 {
			if nm := mask | (1 << uint(i)); c.legalStatic(nm) {
				mask = nm
			}
		}
	}
	// MustKeep 防护在旧档中必须已生效：尝试打开某个备选覆盖及其依赖闭包
	for pi := range c.cover {
		if !c.keep[pi] || mask&c.cover[pi] != 0 {
			continue
		}
		fixed := false
		for j := 0; j < n && !fixed; j++ {
			if c.cover[pi]>>uint(j)&1 == 0 {
				continue
			}
			cand := mask | closure(c, j)
			if c.legalStatic(cand) {
				mask = cand
				fixed = true
			}
		}
		if !fixed {
			c.keep[pi] = false // 无法合法生效则降级为普通防护
		}
	}
	// 把 keep 调整写回输入
	for pi := range c.cover {
		p.Protections[pi].MustKeep = c.keep[pi]
	}
	p.Initial = map[string]bool{}
	for i := 0; i < n; i++ {
		p.Initial[ids[i]] = mask>>uint(i)&1 == 1
	}
	return p
}

// closure 返回打开开关 j 所需的依赖闭包（含 j 自身）的位掩码。
func closure(c *compiled, j int) uint64 {
	var m uint64
	m |= 1 << uint(j)
	for changed := true; changed; {
		changed = false
		for i := 0; i < c.n; i++ {
			if m>>uint(i)&1 == 1 {
				if nm := m | c.depBits[i]; nm != m {
					m = nm
					changed = true
				}
			}
		}
	}
	return m
}

// CellResult 是一个隔离分量的求解结果：要么是最小代价方案，要么是冲突证据。
type CellResult struct {
	Plan     *Plan     `json:"plan,omitempty"`
	Evidence *Evidence `json:"evidence,omitempty"`
}

// ScaleSolver 对一批隔离分量逐个求解并缓存结果；单项预算更新只重解
// 受影响的分量，其余分量沿用缓存。solves 记录实际重求解的分量次数。
type ScaleSolver struct {
	cells   []*Problem
	results []CellResult
	solves  int
}

func NewScaleSolver(cells []*Problem) *ScaleSolver {
	return &ScaleSolver{cells: cells}
}

// SolveAll 全量求解所有分量，返回结果（同时缓存）。
func (s *ScaleSolver) SolveAll() []CellResult {
	s.results = make([]CellResult, len(s.cells))
	for i, cell := range s.cells {
		s.results[i] = s.solveCell(cell)
	}
	return s.results
}

func (s *ScaleSolver) solveCell(cell *Problem) CellResult {
	s.solves++
	plan, ev, err := Solve(cell)
	if err != nil {
		return CellResult{Evidence: &Evidence{Kind: "invalid", Note: err.Error()}}
	}
	if ev != nil {
		return CellResult{Evidence: ev}
	}
	return CellResult{Plan: plan}
}

// UpdateBudget 执行单项预算更新：仅重解受影响的分量，返回实际重解的分量下标。
func (s *ScaleSolver) UpdateBudget(cell, stage, value int) []int {
	if s.results == nil {
		s.SolveAll()
	}
	s.cells[cell].Budgets[stage] = value
	s.results[cell] = s.solveCell(s.cells[cell])
	return []int{cell}
}

// SolveCount 返回至今实际求解过的分量次数（用于核对增量重解范围）。
func (s *ScaleSolver) SolveCount() int { return s.solves }

// Results 返回当前缓存的全量结果。
func (s *ScaleSolver) Results() []CellResult { return s.results }
