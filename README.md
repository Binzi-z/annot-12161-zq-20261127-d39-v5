# 防护开关组合的最小安全配置

题面见 task/PROMPT.txt。仓库附本地合成输入及其格式检查。

## 实现（`guard/` 包，仅 Go 标准库）

- **模型**（`guard/model.go`）：布尔开关（含翻转代价）、模块依赖 `requires`、
  互斥 `mutex`、防护 `protections`（一项防护可由多个互不相容的备选开关覆盖，
  `mustKeep` 表示已生效且必需的隔离项）、逐阶段资源预算 `budgets`、旧档 `initial`。
- **求解**（`guard/solve.go`）：在状态空间 `(配置掩码, 阶段, 阶段内已花费)` 上跑
  Dijkstra，枚举出从旧档到满足全部新要求的**最小代价合法序列**；任何中间状态
  都校验依赖/互斥/隔离不变式（mustKeep 防护不得失去覆盖）。
- **冲突证据**（`guard/evidence.go`）：不可行时给出最小可独立复验的证据——
  `unsat-core`（删除极小的不可满足约束子集，穷举复验）、`budget-shortfall`
  （最小代价 > 预算总和）、`stage-infeasible`（总预算够但阶段粒度放不下）、
  `invariant-barrier`（障碍恰是过渡不变式）、`unreachable`。
  `VerifyEvidence` 只凭输入与证据本身重新推导，CLI `verify-evidence` 可独立复核。
- **隔离分量**（`guard/scale.go`）：`SplitComponents` 按约束图并查集拆分；
  `GenScale` 确定性生成十万合成开关（约 1.6 万个隔离分量，各自带阶段预算）；
  `ScaleSolver.UpdateBudget` 执行单项预算更新时**只重解受影响分量**，
  测试以全量重解逐分量对照。
- **应用器**（`guard/apply.go` + `guard/cli.go` + `cmd/guardplan`）：
  受控进程逐步应用方案，每次翻转后把真实本地快照落盘（临时文件 + 改名）；
  支持受控中断（`-stop-after`）、故障注入（`-fail-flip`）与同一平价替代方案回退
  （回滚已应用翻转后改走等代价替代方案，代价不等则拒绝）。

## 用法

```
go run ./cmd/guardplan plan   -problem p.json -out plan.json [-evidence ev.json] [-fallback-for x,y]
go run ./cmd/guardplan apply  -problem p.json -plan plan.json -snapshot snap.json [-stop-after N] [-fail-flip ID]
go run ./cmd/guardplan verify-evidence -problem p.json -evidence ev.json
```

退出码：0 成功（含平价回退）/ 10 受控部分应用 / 11 阶段预算耗尽 /
12 开关失败且无平价替代 / 13 非法状态 / 14 规划不可行 / 15 证据复验不通过。

## 测试（`go test ./...`）

- 求解最优性：小模型上与独立 Bellman-Ford 对照实现逐实例比对，并回放校验每个中间状态。
- 证据：五类证据的生成与独立复验（含“删一条即通过”的极小性负面对照）。
- 十万开关：单项预算更新实际重解的分量集合、求解次数与全量重解结果对照。
- 受控进程（子进程 + 真实磁盘快照）三项复测：一半选项持久化、仅阶段预算耗尽、
  同一平价替代方案回退。
