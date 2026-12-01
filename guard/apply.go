package guard

import (
	"encoding/json"
	"fmt"
	"os"
)

// Snapshot 是真实落在本地磁盘上的配置快照：每次成功翻转后整体重写，
// 因此进程在任意时刻中断，磁盘上都是某个合法前缀对应的状态。
type Snapshot struct {
	Values  map[string]bool `json:"values"`  // 当前各开关取值
	Applied []string        `json:"applied"` // 本次运行已生效的翻转（净额）
	Stage   int             `json:"stage"`   // 当前所处阶段
	Spent   int             `json:"spent"`   // 当前阶段已花费
}

func LoadSnapshot(path string) (*Snapshot, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var s Snapshot
	if err := json.Unmarshal(data, &s); err != nil {
		return nil, fmt.Errorf("解析快照 %s: %w", path, err)
	}
	if s.Values == nil {
		s.Values = map[string]bool{}
	}
	return &s, nil
}

// Save 原子性尽量高地落盘：先写临时文件再改名（Windows 下改名不能覆盖
// 已存在文件，故先删除目标）。
func (s *Snapshot) Save(path string) error {
	data, err := json.MarshalIndent(s, "", "  ")
	if err != nil {
		return err
	}
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, data, 0o644); err != nil {
		return err
	}
	_ = os.Remove(path)
	return os.Rename(tmp, path)
}

// ApplyConfig 控制一次受控应用。
type ApplyConfig struct {
	ProblemPath  string
	PlanPath     string
	SnapshotPath string
	ResultPath   string // 非空时把 ApplyResult 以 JSON 写入该文件
	StopAfter    int    // >=0 时成功应用这么多次翻转后受控停止（模拟中断）
	FailFlip     string // 非空时模拟该开关翻转失败（卡住的开关）
}

// ApplyResult 是应用结果的结构化报告，供父进程复核。
type ApplyResult struct {
	Status     string   `json:"status"` // ok|partial|budget-exhausted|flip-failed|illegal-state|fallback-ok|error
	Applied    []string `json:"applied,omitempty"`
	RolledBack []string `json:"rolledBack,omitempty"`
	Fallback   bool     `json:"fallback,omitempty"`
	Message    string   `json:"message,omitempty"`
}

// 退出码约定：0 成功（含平价回退成功），10 受控部分应用，11 阶段预算耗尽，
// 12 开关翻转失败且无平价替代，13 非法状态，14 规划不可行（证据），1 输入/IO 错误，2 用法错误。
const (
	ExitOK             = 0
	ExitIO             = 1
	ExitUsage          = 2
	ExitPartial        = 10
	ExitBudget         = 11
	ExitFlipFailed     = 12
	ExitIllegal        = 13
	ExitInfeasible     = 14
	ExitEvidenceFailed = 15
)

func statusForCode(code int) string {
	switch code {
	case ExitPartial:
		return "partial"
	case ExitBudget:
		return "budget-exhausted"
	case ExitFlipFailed:
		return "flip-failed"
	case ExitIllegal:
		return "illegal-state"
	}
	return "error"
}

func loadPlanFile(path string) (*Plan, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var pl Plan
	if err := json.Unmarshal(data, &pl); err != nil {
		return nil, fmt.Errorf("解析方案 %s: %w", path, err)
	}
	return &pl, nil
}

// applyStages 按方案逐阶段应用翻转，每步校验预算与过渡不变式并持久化快照。
// 返回退出码；code==ExitFlipFailed 时 failedFlip 为失败的开关 id。
func applyStages(c *compiled, snap *Snapshot, stages [][]string, cfg *ApplyConfig, res *ApplyResult) (code int, failedFlip string) {
	save := func() {
		_ = snap.Save(cfg.SnapshotPath) // 落盘失败不掩盖主流程，由父进程复读快照核对
	}
	mask := c.maskFrom(snap.Values)
	spent := snap.Spent
	flipsDone := 0
	for si := snap.Stage; si < len(stages); si++ {
		if si >= len(c.budgets) {
			res.Message = fmt.Sprintf("方案阶段数 %d 超出预算阶段数 %d", len(stages), len(c.budgets))
			return ExitIllegal, ""
		}
		for _, id := range stages[si] {
			if cfg.StopAfter >= 0 && flipsDone >= cfg.StopAfter {
				snap.Stage, snap.Spent = si, spent
				save()
				res.Message = fmt.Sprintf("受控停止：已应用 %d 次翻转", flipsDone)
				return ExitPartial, ""
			}
			if id == cfg.FailFlip {
				snap.Stage, snap.Spent = si, spent
				save()
				return ExitFlipFailed, id
			}
			idx, ok := c.index[id]
			if !ok {
				res.Message = "方案引用未知开关: " + id
				return ExitIllegal, ""
			}
			cost := c.costs[idx]
			if spent+cost > c.budgets[si] {
				snap.Stage, snap.Spent = si, spent
				save()
				res.Message = fmt.Sprintf("阶段 %d 预算耗尽：翻转 %s 需 %d，仅剩 %d",
					si, id, cost, c.budgets[si]-spent)
				return ExitBudget, ""
			}
			nm := mask ^ (uint64(1) << uint(idx))
			if !c.legalTrans(nm) {
				snap.Stage, snap.Spent = si, spent
				save()
				res.Message = "翻转 " + id + " 后状态违反依赖/互斥/隔离不变式"
				return ExitIllegal, ""
			}
			mask = nm
			spent += cost
			flipsDone++
			snap.Values[id] = nm>>uint(idx)&1 == 1
			snap.Applied = append(snap.Applied, id)
			snap.Stage, snap.Spent = si, spent
			save()
			res.Applied = append(res.Applied, id)
		}
		spent = 0
	}
	snap.Stage, snap.Spent = len(stages), 0
	save()
	return ExitOK, ""
}

// RunApply 在受控进程中执行一次方案应用，返回结构化结果与建议退出码。
// 若某开关翻转失败且方案附带同一平价的替代方案，则回滚本次已应用的翻转
// 后改按替代方案执行（回退后按新方案重新计费，模拟变更单重新审批）。
func RunApply(cfg *ApplyConfig) (*ApplyResult, int) {
	res := &ApplyResult{}
	finish := func(code int) (*ApplyResult, int) {
		if res.Status == "" {
			res.Status = statusForCode(code)
		}
		if cfg.ResultPath != "" {
			if data, err := json.MarshalIndent(res, "", "  "); err == nil {
				_ = os.WriteFile(cfg.ResultPath, data, 0o644)
			}
		}
		return res, code
	}
	prob, err := LoadProblem(cfg.ProblemPath)
	if err != nil {
		res.Message = err.Error()
		return finish(ExitIO)
	}
	c, err := compile(prob)
	if err != nil {
		res.Message = err.Error()
		return finish(ExitIO)
	}
	plan, err := loadPlanFile(cfg.PlanPath)
	if err != nil {
		res.Message = err.Error()
		return finish(ExitIO)
	}
	snap, err := LoadSnapshot(cfg.SnapshotPath)
	if err != nil {
		res.Message = err.Error()
		return finish(ExitIO)
	}
	if !c.legalTrans(c.maskFrom(snap.Values)) {
		res.Message = "快照当前状态违反依赖/互斥/隔离不变式"
		return finish(ExitIllegal)
	}
	code, failed := applyStages(c, snap, plan.Stages, cfg, res)
	if code == ExitFlipFailed && failed != "" {
		fb := plan.Fallbacks[failed]
		if fb == nil {
			res.Message = "开关 " + failed + " 翻转失败，且无替代方案"
			return finish(ExitFlipFailed)
		}
		if fb.TotalCost != plan.TotalCost {
			res.Message = fmt.Sprintf("开关 %s 的替代方案代价 %d 与原方案 %d 不等，拒绝回退",
				failed, fb.TotalCost, plan.TotalCost)
			return finish(ExitFlipFailed)
		}
		// 回滚本次已应用的翻转（逆序），回到旧档状态
		mask := c.maskFrom(snap.Values)
		for i := len(res.Applied) - 1; i >= 0; i-- {
			id := res.Applied[i]
			idx := c.index[id]
			mask ^= uint64(1) << uint(idx)
			if !c.legalTrans(mask) {
				res.Message = "回滚 " + id + " 后状态非法"
				return finish(ExitIllegal)
			}
			snap.Values[id] = mask>>uint(idx)&1 == 1
			snap.Applied = snap.Applied[:len(snap.Applied)-1]
			_ = snap.Save(cfg.SnapshotPath)
			res.RolledBack = append(res.RolledBack, id)
		}
		res.Applied = nil
		snap.Stage, snap.Spent = 0, 0
		cfg2 := *cfg
		cfg2.FailFlip = ""
		code2, _ := applyStages(c, snap, fb.Stages, &cfg2, res)
		if code2 == ExitOK {
			if !c.coversAll(c.maskFrom(snap.Values)) {
				res.Message = "替代方案执行完毕但未满足全部新要求"
				return finish(ExitIllegal)
			}
			res.Status = "fallback-ok"
			res.Fallback = true
			res.Message = "开关 " + failed + " 失败，已回退到同一平价替代方案"
			return finish(ExitOK)
		}
		return finish(code2)
	}
	if code == ExitOK {
		if !c.coversAll(c.maskFrom(snap.Values)) {
			res.Message = "方案执行完毕但未满足全部新要求"
			return finish(ExitIllegal)
		}
		res.Status = "ok"
		res.Message = fmt.Sprintf("方案应用完成，总代价 %d", plan.TotalCost)
		return finish(ExitOK)
	}
	return finish(code)
}
