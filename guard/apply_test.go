package guard

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

// TestHelperProcess 是受控子进程入口：父进程以 GUARD_HELPER=1 重启本测试
// 二进制，子进程在 "--" 之后接过 CLI 参数并执行真正的 guard.Main。
func TestHelperProcess(t *testing.T) {
	if os.Getenv("GUARD_HELPER") != "1" {
		return
	}
	sep := -1
	for i, a := range os.Args {
		if a == "--" {
			sep = i
			break
		}
	}
	if sep < 0 {
		os.Exit(ExitUsage)
	}
	os.Exit(Main(os.Args[sep+1:]))
}

// runChild 以受控子进程方式运行 guardplan CLI，返回退出码与合并输出。
func runChild(t *testing.T, args ...string) (int, string) {
	t.Helper()
	full := append([]string{"-test.run=^TestHelperProcess$", "--"}, args...)
	cmd := exec.Command(os.Args[0], full...)
	cmd.Env = append(os.Environ(), "GUARD_HELPER=1")
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	err := cmd.Run()
	if err == nil {
		return 0, out.String()
	}
	var ee *exec.ExitError
	if errors.As(err, &ee) {
		return ee.ExitCode(), out.String()
	}
	t.Fatalf("子进程启动失败: %v", err)
	return -1, ""
}

func writeTempJSON(t *testing.T, dir, name string, v interface{}) string {
	t.Helper()
	data, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, data, 0o644); err != nil {
		t.Fatal(err)
	}
	return path
}

func readResult(t *testing.T, path string) *ApplyResult {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var res ApplyResult
	if err := json.Unmarshal(data, &res); err != nil {
		t.Fatal(err)
	}
	return &res
}

// sixOptionProblem 构造 6 个独立开关、各覆盖一项防护的问题。
func sixOptionProblem() *Problem {
	p := &Problem{
		Initial: map[string]bool{},
		Budgets: []int{10},
	}
	for _, id := range []string{"a", "b", "c", "d", "e", "f"} {
		p.Options = append(p.Options, Option{ID: id, Cost: 1})
		p.Protections = append(p.Protections, Protection{Name: "P_" + id, Covers: []string{id}})
		p.Initial[id] = false
	}
	return p
}

// 复测一：受控进程在一半翻转处停止，磁盘快照必须恰好持久化前一半选项，
// 且从快照状态重新规划得到的剩余代价与原方案一致。
func TestHalfOptionsPersisted(t *testing.T) {
	dir := t.TempDir()
	prob := sixOptionProblem()
	plan, ev, err := Solve(prob)
	if err != nil || ev != nil {
		t.Fatalf("规划失败: %v %+v", err, ev)
	}
	if plan.TotalCost != 6 {
		t.Fatalf("总代价 = %d，期望 6", plan.TotalCost)
	}
	probPath := writeTempJSON(t, dir, "problem.json", prob)
	planPath := writeTempJSON(t, dir, "plan.json", plan)
	snapPath := writeTempJSON(t, dir, "snap.json", &Snapshot{
		Values: map[string]bool{"a": false, "b": false, "c": false, "d": false, "e": false, "f": false},
	})
	resPath := filepath.Join(dir, "result.json")

	code, out := runChild(t, "apply",
		"-problem", probPath, "-plan", planPath, "-snapshot", snapPath,
		"-result", resPath, "-stop-after", "3")
	if code != ExitPartial {
		t.Fatalf("退出码 = %d，期望 %d（受控部分应用）\n%s", code, ExitPartial, out)
	}
	res := readResult(t, resPath)
	if res.Status != "partial" || len(res.Applied) != 3 {
		t.Fatalf("结果 = %+v，期望 partial 且应用 3 次翻转", res)
	}

	// 真实磁盘快照：恰好前一半选项为 true，其余为 false
	snap, err := LoadSnapshot(snapPath)
	if err != nil {
		t.Fatal(err)
	}
	half := plan.Stages[0][:3]
	for _, id := range half {
		if !snap.Values[id] {
			t.Fatalf("快照中 %s 应为 true", id)
		}
	}
	for _, id := range plan.Stages[0][3:] {
		if snap.Values[id] {
			t.Fatalf("快照中 %s 应仍为 false", id)
		}
	}
	if len(snap.Applied) != 3 {
		t.Fatalf("快照记录的已应用翻转 = %v", snap.Applied)
	}

	// 从快照状态续规划：剩余代价应恰为另一半
	prob2 := sixOptionProblem()
	prob2.Initial = snap.Values
	plan2, ev2, err := Solve(prob2)
	if err != nil || ev2 != nil {
		t.Fatalf("续规划失败: %v %+v", err, ev2)
	}
	if plan2.TotalCost != 3 {
		t.Fatalf("剩余代价 = %d，期望 3", plan2.TotalCost)
	}
}

// 复测二：唯一失败原因是阶段预算耗尽——第一次翻转落盘，第二次因预算不足停止。
func TestStageBudgetExhaustionOnly(t *testing.T) {
	dir := t.TempDir()
	prob := sixOptionProblem()
	prob.Budgets = []int{1, 10} // 阶段 0 只够一次翻转
	// 手工方案：阶段 0 要翻 a、b 两次，必然在 b 上耗尽预算
	plan := &Plan{TotalCost: 6, Stages: [][]string{{"a", "b"}, {"c", "d", "e", "f"}}}
	probPath := writeTempJSON(t, dir, "problem.json", prob)
	planPath := writeTempJSON(t, dir, "plan.json", plan)
	snapPath := writeTempJSON(t, dir, "snap.json", &Snapshot{
		Values: map[string]bool{"a": false, "b": false, "c": false, "d": false, "e": false, "f": false},
	})
	resPath := filepath.Join(dir, "result.json")

	code, out := runChild(t, "apply",
		"-problem", probPath, "-plan", planPath, "-snapshot", snapPath, "-result", resPath)
	if code != ExitBudget {
		t.Fatalf("退出码 = %d，期望 %d（预算耗尽）\n%s", code, ExitBudget, out)
	}
	res := readResult(t, resPath)
	if res.Status != "budget-exhausted" {
		t.Fatalf("状态 = %s，期望 budget-exhausted（唯一的失败原因）", res.Status)
	}
	if len(res.Applied) != 1 || res.Applied[0] != "a" {
		t.Fatalf("只有 a 应已应用: %v", res.Applied)
	}
	snap, err := LoadSnapshot(snapPath)
	if err != nil {
		t.Fatal(err)
	}
	if !snap.Values["a"] || snap.Values["b"] {
		t.Fatalf("快照应为 a=true b=false，实际 %v", snap.Values)
	}
}

// 复测三：开关 x 翻转失败，回滚已应用翻转后改走同一平价的替代方案（y 覆盖 A）。
func TestEqualCostAlternativeFallback(t *testing.T) {
	dir := t.TempDir()
	prob := &Problem{
		Options: []Option{{ID: "x", Cost: 2}, {ID: "y", Cost: 2}, {ID: "z", Cost: 1}},
		Mutex:   [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "A", Covers: []string{"x", "y"}},
			{Name: "B", Covers: []string{"z"}},
		},
		Initial: map[string]bool{"x": false, "y": false, "z": false},
		Budgets: []int{5},
	}
	// 主方案先翻 z 再翻 x；x 故障时回退到平价方案 z+y（总代价同为 3）
	plan := &Plan{
		TotalCost: 3,
		Stages:    [][]string{{"z", "x"}},
		Fallbacks: map[string]*Plan{
			"x": {TotalCost: 3, Stages: [][]string{{"z", "y"}}},
		},
	}
	probPath := writeTempJSON(t, dir, "problem.json", prob)
	planPath := writeTempJSON(t, dir, "plan.json", plan)
	snapPath := writeTempJSON(t, dir, "snap.json", &Snapshot{
		Values: map[string]bool{"x": false, "y": false, "z": false},
	})
	resPath := filepath.Join(dir, "result.json")

	code, out := runChild(t, "apply",
		"-problem", probPath, "-plan", planPath, "-snapshot", snapPath,
		"-result", resPath, "-fail-flip", "x")
	if code != ExitOK {
		t.Fatalf("退出码 = %d，期望 0（平价回退成功）\n%s", code, out)
	}
	res := readResult(t, resPath)
	if res.Status != "fallback-ok" || !res.Fallback {
		t.Fatalf("结果 = %+v，期望 fallback-ok", res)
	}
	if len(res.RolledBack) != 1 || res.RolledBack[0] != "z" {
		t.Fatalf("应回滚 z: %v", res.RolledBack)
	}
	snap, err := LoadSnapshot(snapPath)
	if err != nil {
		t.Fatal(err)
	}
	if snap.Values["x"] || !snap.Values["y"] || !snap.Values["z"] {
		t.Fatalf("快照应为 x=false y=true z=true，实际 %v", snap.Values)
	}
	// 独立校验：最终快照满足全部新要求（A 由备选 y 覆盖）
	if err := CheckGoal(prob, snap.Values); err != nil {
		t.Fatalf("终态不满足新要求: %v", err)
	}
}

// CLI 往返：不可行输入写出证据，verify-evidence 独立复验通过。
func TestPlanEvidenceRoundTrip(t *testing.T) {
	dir := t.TempDir()
	prob := &Problem{
		Options:  []Option{{ID: "x", Cost: 1}, {ID: "y", Cost: 1}},
		Requires: [][2]string{{"x", "y"}},
		Mutex:    [][2]string{{"x", "y"}},
		Protections: []Protection{
			{Name: "P", Covers: []string{"x"}},
		},
		Initial: map[string]bool{},
		Budgets: []int{10},
	}
	probPath := writeTempJSON(t, dir, "problem.json", prob)
	evPath := filepath.Join(dir, "ev.json")
	planPath := filepath.Join(dir, "plan.json")

	code, out := runChild(t, "plan", "-problem", probPath, "-out", planPath, "-evidence", evPath)
	if code != ExitInfeasible {
		t.Fatalf("plan 退出码 = %d，期望 %d\n%s", code, ExitInfeasible, out)
	}
	code, out = runChild(t, "verify-evidence", "-problem", probPath, "-evidence", evPath)
	if code != ExitOK {
		t.Fatalf("verify-evidence 退出码 = %d，期望 0\n%s", code, out)
	}
}
