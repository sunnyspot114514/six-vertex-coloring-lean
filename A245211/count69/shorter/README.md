# Verified shorter proof for the 69-factor H1 target

[中文说明](README.zh-CN.md) · [Candidate source](proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean) · [Verification record](verification.json)

This directory contains a separate candidate for replacing the existing upstream proof of

```lean
∀ n : ℕ, Squarefree n → n.primeFactors.card = 69 →
  OeisA245211.a n ≠ n
```

The target is already solved upstream by **PatrikCarvalho's [PR #50426](https://github.com/lefttosolve2/open-math-agents/pull/50426)**, merged at **2026-11-29 02:18:53 UTC**. Our parent reduction [#36556](https://github.com/lefttosolve2/open-math-agents/pull/36556) merged at **2026-11-28 19:45:18 UTC**.

**Current status: verified and published.** **Submitted as [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364) at 2026-11-30 06:37:14 UTC (14:37:14 Beijing time). The PR is open, its [upstream check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582) is in progress, and it has not merged.** The earlier independent accepted verdict is separate from the running upstream check. [Run 46275346413](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46275346413), job `141385229970`, checked source commit [`42d7b76d36a0`](https://github.com/sunnyspot114514/six-vertex-coloring-lean/commit/42d7b76d36a0daa5507863947bb01f4e7cfcda85) and returned **`accepted` at 2026-11-29 14:59:49.6052620 UTC** (**22:59:49.6052620 Beijing time**). The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The four original checker artifacts are preserved in [verification/](verification/).

## What becomes shorter

The modular position test now uses the starting residue forced by the product identity, followed by `walkOK` around the cycle. The `anchor`, `closedWalk`, and `fastPrefix` early-rejection machinery, together with lemmas needed only for that machinery, has been removed. Generic permutation, intermediate-deletion, and value-mapping lemmas that the final theorem does not use have also been removed.

The prime-cycle and token-allocation framework, the six finite-certificate statements, the Lucas primality proof, and the final 69-factor theorem retain their content from our original implementation. The finite certificates were recomputed and accepted by the Lean kernel under the simpler test definition. This is a substantive reduction in proof machinery, not a change in notation or whitespace.

| Version | Length after removing comments and whitespace |
|---|---:|
| Upstream proof merged by #50426 | 30,916 characters |
| This candidate | 21,337 characters |
| Reduction | 9,579 characters (30.98%) |

The upstream comparison script is preserved as [prooflen.py](prooflen.py). The candidate has **35,070 UTF-8 bytes** and SHA-256 `aa3788d9202c6d8509fc7f9bfced624009303868bacbdbf8b1dc493f6c15b2fe`. Character counts under the comparison rule are distinct from raw byte counts.

## Original proof and attribution

Our original **53,565-byte** proof remains in [../proofs/](../proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean), with SHA-256 `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`. Its [accepted run 46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075) and all original artifacts are preserved in [../verification/](../verification/). The earlier acceptance applies to that original file; it is not reused as a verdict for this candidate.

**dot supplied the 69-factor direction and the modulo-5, 7, 11, 13 exclusion report.** Our implementation independently reproduced that route, found the modulo-3, 5, 7, 11 certificate, and formalized it using existing cycle and allocation results. The original documentation preserves those dependencies and contributions.

The original proof was never submitted as an upstream PR. **Upstream first-solve credit for this H1 target remains with PatrikCarvalho and #50426.** This candidate is prepared as a shorter replacement. It does not claim a new solution of the already-solved leaf, the remaining H2, or the full A245211 conjecture.

## Submission record

The verified replacement was submitted by `sunnyspot114514` as [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364) from [`sunnyspot114514:proof/a245211-count69-shorter`](https://github.com/sunnyspot114514/open-math-agents/tree/proof/a245211-count69-shorter), head `bb93801d3af62a87817a850fda2236ab904fc93f`, into `main`. The PR changes exactly one proof file, blob `f46fe8e3333e38c6bb2bbed2d31354a51baf9046`. [PR_BODY.md](PR_BODY.md) records the submitted body.

The PR was created through the computer-side GitHub CLI in Devspace at **2026-11-30 06:37:14 UTC (14:37:14 Beijing time)**. It is **open**, [upstream run 46367638582](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582), job `141676931344`, is **in progress**, and the PR has **not merged**. [verification.json](verification.json) keeps the independent accepted verdict, actual PR creation, and pending upstream result separate.

### Earlier attempt on 29 November 2026 (UTC)

That attempt was blocked: the GitHub integration returned HTTP 403, and the browser comparison page returned HTTP 502. No PR had been created at that stage. These errors preceded the retry below and the successful creation of #141364.

### Retry on 30 November 2026 (Beijing time)

The branch was rebased on upstream commit `d9b85b635f12e0821974482733bbaa4d80af7106`; the comparison contains exactly one modified proof file, still blob `f46fe8e3333e38c6bb2bbed2d31354a51baf9046`. The proof bytes and recorded accepted verdict are unchanged. The computer-side GitHub CLI was connected and authenticated as `sunnyspot114514`, but creation returned HTTP 504 through `gh pr create` and HTTP 502 through the REST API; a direct GraphQL request returned a non-JSON server response. The browser comparison page also returned HTTP 502. The subsequent exact-branch PR lookup remained empty, checked at **2026-11-29 22:10:38 UTC (30 November, 06:10:38 Beijing time)**. At that historical checkpoint there was no PR number or upstream checker result; PR #141364 was created later at the time recorded above.
