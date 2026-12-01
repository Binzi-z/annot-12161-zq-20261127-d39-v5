package guard

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"strings"
)

const usageText = `用法:
  guardplan plan   -problem p.json -out plan.json [-evidence ev.json] [-fallback-for id1,id2]
  guardplan apply  -problem p.json -plan plan.json -snapshot snap.json [-result res.json]
                   [-stop-after N] [-fail-flip ID]
  guardplan verify-evidence -problem p.json -evidence ev.json

退出码: 0 成功(含平价回退) 10 受控部分应用 11 阶段预算耗尽 12 开关失败且无平价替代
        13 非法状态 14 规划不可行(已写证据) 15 证据复验不通过 1 IO/输入错误 2 用法错误
`

// Main 是 CLI 入口，返回进程退出码；cmd/guardplan 与测试中的受控子进程共用。
func Main(args []string) int {
	if len(args) == 0 {
		fmt.Fprint(os.Stderr, usageText)
		return ExitUsage
	}
	switch args[0] {
	case "plan":
		return cliPlan(args[1:])
	case "apply":
		return cliApply(args[1:])
	case "verify-evidence":
		return cliVerifyEvidence(args[1:])
	}
	fmt.Fprint(os.Stderr, usageText)
	return ExitUsage
}

func cliPlan(args []string) int {
	fs := flag.NewFlagSet("plan", flag.ContinueOnError)
	problem := fs.String("problem", "", "问题输入 JSON")
	out := fs.String("out", "", "方案输出 JSON")
	evidence := fs.String("evidence", "", "不可行时证据输出 JSON")
	fallbackFor := fs.String("fallback-for", "", "为这些开关预计算平价替代方案，逗号分隔")
	if err := fs.Parse(args); err != nil {
		return ExitUsage
	}
	if *problem == "" || *out == "" {
		fmt.Fprintln(os.Stderr, "plan 需要 -problem 与 -out")
		return ExitUsage
	}
	p, err := LoadProblem(*problem)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	var forIds []string
	if *fallbackFor != "" {
		forIds = strings.Split(*fallbackFor, ",")
	}
	plan, ev, err := SolveWithFallbacks(p, forIds)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	if ev != nil {
		if *evidence == "" {
			fmt.Fprintln(os.Stderr, "规划不可行但未指定 -evidence")
			return ExitUsage
		}
		if err := writeJSON(*evidence, ev); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return ExitIO
		}
		fmt.Printf("不可行，证据类型 %s 已写入 %s\n", ev.Kind, *evidence)
		return ExitInfeasible
	}
	if err := writeJSON(*out, plan); err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	fmt.Printf("最小代价 %d，方案已写入 %s\n", plan.TotalCost, *out)
	return ExitOK
}

func cliApply(args []string) int {
	fs := flag.NewFlagSet("apply", flag.ContinueOnError)
	problem := fs.String("problem", "", "问题输入 JSON")
	plan := fs.String("plan", "", "方案 JSON")
	snapshot := fs.String("snapshot", "", "本地配置快照 JSON")
	result := fs.String("result", "", "结构化结果输出 JSON")
	stopAfter := fs.Int("stop-after", -1, "成功应用 N 次翻转后受控停止")
	failFlip := fs.String("fail-flip", "", "模拟该开关翻转失败")
	if err := fs.Parse(args); err != nil {
		return ExitUsage
	}
	if *problem == "" || *plan == "" || *snapshot == "" {
		fmt.Fprintln(os.Stderr, "apply 需要 -problem、-plan 与 -snapshot")
		return ExitUsage
	}
	res, code := RunApply(&ApplyConfig{
		ProblemPath:  *problem,
		PlanPath:     *plan,
		SnapshotPath: *snapshot,
		ResultPath:   *result,
		StopAfter:    *stopAfter,
		FailFlip:     *failFlip,
	})
	data, _ := json.Marshal(res)
	fmt.Println(string(data))
	return code
}

func cliVerifyEvidence(args []string) int {
	fs := flag.NewFlagSet("verify-evidence", flag.ContinueOnError)
	problem := fs.String("problem", "", "问题输入 JSON")
	evidence := fs.String("evidence", "", "证据 JSON")
	if err := fs.Parse(args); err != nil {
		return ExitUsage
	}
	if *problem == "" || *evidence == "" {
		fmt.Fprintln(os.Stderr, "verify-evidence 需要 -problem 与 -evidence")
		return ExitUsage
	}
	p, err := LoadProblem(*problem)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	data, err := os.ReadFile(*evidence)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	var ev Evidence
	if err := json.Unmarshal(data, &ev); err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitIO
	}
	if err := VerifyEvidence(p, &ev); err != nil {
		fmt.Fprintln(os.Stderr, err)
		return ExitEvidenceFailed
	}
	fmt.Printf("证据复验通过: %s\n", ev.Kind)
	return ExitOK
}

func writeJSON(path string, v interface{}) error {
	data, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, data, 0o644)
}
