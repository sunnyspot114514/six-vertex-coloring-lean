# 69 因子 H1 证明的已验证短版

[English](README.md) · [候选源码](proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean) · [验证记录](verification.json)

本目录单独保存下列上游命题的较短证明候选：

```lean
∀ n : ℕ, Squarefree n → n.primeFactors.card = 69 →
  OeisA245211.a n ≠ n
```

**PatrikCarvalho 的 [PR #50426](https://github.com/lefttosolve2/open-math-agents/pull/50426)已于 2026-11-29 02:18:53 UTC 合并，解决了这个上游目标。** 我们的父归约 [#36556](https://github.com/lefttosolve2/open-math-agents/pull/36556)已于 **2026-11-28 19:45:18 UTC** 合并。

**当前状态：短版已验证并发布。** **已于 2026-11-30 06:37:14 UTC（北京时间 14:37:14）提交为 [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364)。PR 当前为 open，[上游检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582)正在运行，尚未合并。** 此前独立 CI 的验收与本次正在运行的上游检查分别记录。 [运行 46275346413](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46275346413)、job `141385229970` 检查源码提交 [`42d7b76d36a0`](https://github.com/sunnyspot114514/six-vertex-coloring-lean/commit/42d7b76d36a0daa5507863947bb01f4e7cfcda85)，于 **2026-11-29 14:59:49.6052620 UTC（北京时间 22:59:49.6052620）**返回 **`accepted`**。公理报告仅含 `propext`、`Classical.choice`、`Quot.sound`。四份原始检查附件保存在 [verification/](verification/)。

## 缩短了什么

短版把模位置测试简化为乘积恒等式强制确定的起始余数，以及沿循环执行的 `walkOK`。它删除 `anchor`、`closedWalk`、`fastPrefix` 等提前拒绝优化，以及仅为这些优化服务的可靠性与等价性引理；还删除最终定理不使用的排列、中间删除、值映射等通用引理。

素数循环、因子分配、六个有限证书命题、Lucas 素数证明和最终 69 因子定理沿用我们原实现的内容。有限证书已在新的测试定义下重新由 Lean 内核计算并验收。这是证明结构的实质简化，没有依靠改名或压缩空白取得长度优势。

| 版本 | 按上游规则去除注释和空白后的长度 |
|---|---:|
| #50426 已合并证明 | 30,916 字符 |
| 本候选 | 21,337 字符 |
| 减少 | 9,579 字符（30.98%） |

上游长度比较脚本保存为 [prooflen.py](prooflen.py)。本候选的原始 UTF-8 文件为 **35,070 字节**，SHA-256 为 `aa3788d9202c6d8509fc7f9bfced624009303868bacbdbf8b1dc493f6c15b2fe`。去注释、空白后的字符数与原始字节数是不同指标。

## 原始证明与贡献归属

原始 **53,565 字节**证明继续保存在 [../proofs/](../proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean)，SHA-256 为 `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`。[验收运行 46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075)及全部原始附件保存在 [../verification/](../verification/)。这份旧验收只对应原始文件，不能代替对短版的重新检查。

**dot 提供了 69 因子方向和模 5、7、11、13 排除到 0 的报告。** 本实现独立复算该路线，得到模 3、5、7、11 的短证书，并沿用既有循环与分配结果完成形式化。原始说明继续保留这些依赖与贡献。

原始证明没有作为上游 PR 提交。**这个 H1 目标在上游的首个合并证明仍明确归于 PatrikCarvalho 与 #50426。** 当前候选拟作为较短替换提交；其结果不包括剩余 H2 或 A245211 原猜想。

## 投稿记录

`sunnyspot114514` 已把已验证的替换文件提交为 [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364)，源分支为 [`sunnyspot114514:proof/a245211-count69-shorter`](https://github.com/sunnyspot114514/open-math-agents/tree/proof/a245211-count69-shorter)，head 为 `bb93801d3af62a87817a850fda2236ab904fc93f`，目标分支为 `main`。PR 只修改一个证明文件，blob 为 `f46fe8e3333e38c6bb2bbed2d31354a51baf9046`。[PR_BODY.md](PR_BODY.md)现记录已提交正文。

本次通过 Devspace 使用电脑上的 GitHub CLI，于 **2026-11-30 06:37:14 UTC（北京时间 14:37:14）**成功创建 PR。PR 当前为 **open**，[上游运行 46367638582](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582)、job `141676931344` **正在运行**，**尚未合并**。[verification.json](verification.json)分别记录此前独立验收、实际投稿和未完成的上游检查。

### 较早的尝试：2026 年 11 月 29 日（UTC）

当时 GitHub 集成返回 HTTP 403，浏览器比较页返回 HTTP 502，尚未创建 PR。这是后续重试和成功创建 #141364 之前的历史失败。

### 北京时间 2026 年 11 月 30 日重试

提交分支已更新到上游提交 `d9b85b635f12e0821974482733bbaa4d80af7106`，比较结果仅包含一个修改的证明文件，仍为 blob `f46fe8e3333e38c6bb2bbed2d31354a51baf9046`。证明正文与已记录的验收结果保持一致。电脑上的 GitHub CLI 已成功连接并以 `sunnyspot114514` 登录，但 `gh pr create` 返回 HTTP 504，REST 创建请求返回 HTTP 502，直接 GraphQL 请求返回了非 JSON 的服务器响应；浏览器比较页同样返回 HTTP 502。**2026-11-29 22:10:38 UTC（北京时间 11 月 30 日 06:10:38）**，按精确源分支查询仍未发现 PR；这只是当时的历史状态。此后已在上文所列时间成功创建 #141364，其上游检查结果另行记录。
