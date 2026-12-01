// Package guard 在原生 Windows 上仅用 Go 标准库模拟安全防护配置的变更规划。
//
// 模型：一组布尔开关（合成选项），开关之间有模块依赖（require）与互斥
// （mutex）约束；若干“防护”各自可由一个或多个互不相容的备选开关覆盖；
// 变更按阶段推进，每个阶段有独立的资源预算。要求从旧档（初始配置）出发，
// 找到到达满足全部新要求配置的最小代价合法序列；任何中间状态都不得丢掉
// 已生效且必需的隔离项（MustKeep 防护）。无法变更时给出最小、可独立复验
// 的冲突证据。
package guard

import (
	"encoding/json"
	"fmt"
	"os"
)

// Option 是一个布尔防护开关，Cost 为翻转一次（开或关）的资源代价。
type Option struct {
	ID   string `json:"id"`
	Cost int    `json:"cost"`
}

// Protection 是一项必需防护。Covers 中任一开关为 ON 即视为被覆盖；
// 各备选覆盖通常互不相容（由输入中的 mutex 约束保证）。
// MustKeep 为真表示该防护当前已生效且必需：变更序列的任何中间状态
// 都不得使其失去覆盖。
type Protection struct {
	Name     string   `json:"name"`
	Covers   []string `json:"covers"`
	MustKeep bool     `json:"mustKeep,omitempty"`
}

// Problem 是一次变更规划问题的完整输入。
type Problem struct {
	Options     []Option        `json:"options"`
	Requires    [][2]string     `json:"requires,omitempty"` // a => b：a 为 ON 时 b 必须为 ON
	Mutex       [][2]string     `json:"mutex,omitempty"`    // 两个开关不得同时为 ON
	Protections []Protection    `json:"protections,omitempty"`
	Initial     map[string]bool `json:"initial"` // 旧档：各开关当前值，缺省为 false
	Budgets     []int           `json:"budgets"` // 每阶段资源预算，按阶段顺序
}

// LoadProblem 从 JSON 文件读取问题输入。
func LoadProblem(path string) (*Problem, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var p Problem
	if err := json.Unmarshal(data, &p); err != nil {
		return nil, fmt.Errorf("解析问题文件 %s: %w", path, err)
	}
	return &p, nil
}

// compiled 是 Problem 的位掩码编译形态，仅供内部求解使用（n <= 64）。
type compiled struct {
	n        int
	ids      []string
	index    map[string]int
	costs    []int
	depBits  []uint64 // depBits[i]：i 为 ON 时必须同时为 ON 的开关集合
	mutex    [][2]int
	cover    []uint64 // 每个防护的覆盖位掩码
	protName []string
	keep     []bool
	budgets  []int
	initial  uint64
}

func compile(p *Problem) (*compiled, error) {
	n := len(p.Options)
	if n == 0 {
		return nil, fmt.Errorf("至少需要一个开关")
	}
	if n > 64 {
		return nil, fmt.Errorf("单分量开关数 %d 超过 64，无法按位掩码求解", n)
	}
	c := &compiled{
		n:     n,
		ids:   make([]string, n),
		index: make(map[string]int, n),
		costs: make([]int, n),
	}
	for i, o := range p.Options {
		if o.ID == "" {
			return nil, fmt.Errorf("第 %d 个开关缺少 id", i)
		}
		if _, dup := c.index[o.ID]; dup {
			return nil, fmt.Errorf("开关 id 重复: %s", o.ID)
		}
		if o.Cost < 1 {
			return nil, fmt.Errorf("开关 %s 的翻转代价必须 >= 1", o.ID)
		}
		c.ids[i] = o.ID
		c.index[o.ID] = i
		c.costs[i] = o.Cost
	}
	c.depBits = make([]uint64, n)
	for _, r := range p.Requires {
		a, okA := c.index[r[0]]
		b, okB := c.index[r[1]]
		if !okA || !okB {
			return nil, fmt.Errorf("依赖引用了未知开关: %v", r)
		}
		c.depBits[a] |= 1 << uint(b)
	}
	for _, m := range p.Mutex {
		a, okA := c.index[m[0]]
		b, okB := c.index[m[1]]
		if !okA || !okB {
			return nil, fmt.Errorf("互斥引用了未知开关: %v", m)
		}
		if a == b {
			return nil, fmt.Errorf("互斥两端相同: %v", m)
		}
		c.mutex = append(c.mutex, [2]int{a, b})
	}
	seenProt := map[string]bool{}
	for _, pr := range p.Protections {
		if pr.Name == "" || seenProt[pr.Name] {
			return nil, fmt.Errorf("防护名缺失或重复: %q", pr.Name)
		}
		seenProt[pr.Name] = true
		if len(pr.Covers) == 0 {
			return nil, fmt.Errorf("防护 %s 没有任何备选覆盖", pr.Name)
		}
		var bits uint64
		for _, id := range pr.Covers {
			j, ok := c.index[id]
			if !ok {
				return nil, fmt.Errorf("防护 %s 的覆盖引用了未知开关: %s", pr.Name, id)
			}
			bits |= 1 << uint(j)
		}
		c.cover = append(c.cover, bits)
		c.protName = append(c.protName, pr.Name)
		c.keep = append(c.keep, pr.MustKeep)
	}
	if len(p.Budgets) == 0 {
		return nil, fmt.Errorf("至少需要一个阶段预算")
	}
	for i, b := range p.Budgets {
		if b < 0 {
			return nil, fmt.Errorf("第 %d 阶段预算为负: %d", i, b)
		}
	}
	c.budgets = append([]int(nil), p.Budgets...)
	for id, v := range p.Initial {
		j, ok := c.index[id]
		if !ok {
			return nil, fmt.Errorf("旧档包含未知开关: %s", id)
		}
		if v {
			c.initial |= 1 << uint(j)
		}
	}
	if !c.legalStatic(c.initial) {
		return nil, fmt.Errorf("旧档状态违反依赖或互斥约束")
	}
	if !c.keepsHeld(c.initial) {
		return nil, fmt.Errorf("旧档状态未覆盖某个 MustKeep 防护，输入自相矛盾")
	}
	return c, nil
}

// legalStatic 检查静态约束：依赖与互斥。
func (c *compiled) legalStatic(mask uint64) bool {
	for i := 0; i < c.n; i++ {
		if mask>>uint(i)&1 == 1 && mask&c.depBits[i] != c.depBits[i] {
			return false
		}
	}
	for _, m := range c.mutex {
		if mask>>uint(m[0])&1 == 1 && mask>>uint(m[1])&1 == 1 {
			return false
		}
	}
	return true
}

// keepsHeld 检查所有 MustKeep 防护仍被覆盖（过渡不变式）。
func (c *compiled) keepsHeld(mask uint64) bool {
	for pi := range c.cover {
		if c.keep[pi] && mask&c.cover[pi] == 0 {
			return false
		}
	}
	return true
}

// legalTrans 是过渡状态必须满足的完整不变式。
func (c *compiled) legalTrans(mask uint64) bool {
	return c.legalStatic(mask) && c.keepsHeld(mask)
}

// coversAll 检查是否满足全部新要求（所有防护均被覆盖）。
func (c *compiled) coversAll(mask uint64) bool {
	for pi := range c.cover {
		if mask&c.cover[pi] == 0 {
			return false
		}
	}
	return true
}

func (c *compiled) maskFrom(values map[string]bool) uint64 {
	var mask uint64
	for i, id := range c.ids {
		if values[id] {
			mask |= 1 << uint(i)
		}
	}
	return mask
}

func errUnknownOption(id string) error {
	return fmt.Errorf("未知开关: %s", id)
}

// CheckGoal 独立校验一组开关取值是否满足全部静态约束与新要求。
func CheckGoal(p *Problem, values map[string]bool) error {
	c, err := compile(p)
	if err != nil {
		return err
	}
	m := c.maskFrom(values)
	if !c.legalStatic(m) {
		return fmt.Errorf("状态违反依赖或互斥约束")
	}
	if !c.coversAll(m) {
		return fmt.Errorf("仍有必需防护未被覆盖")
	}
	return nil
}
