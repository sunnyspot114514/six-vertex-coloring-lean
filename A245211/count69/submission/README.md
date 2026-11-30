# Historical H1 submission preparation and current replacement route

The original complete H1 proof was verified and published in this repository, but **was not submitted as an upstream pull request**. The following branch and draft record the preparation of that original 53,565-byte proof:

- Repository: `sunnyspot114514/open-math-agents`
- Branch: `proof/a245211-h3-r1-h2-r1-h1`
- Proof commit: `bd534ee474a82de11222f51e5aa1b34a327abbbd`
- Parent reduction commit: `8e63f49eb9f9116ff40d1b3e71d640c644066d79`
- Exact file: `proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean`
- SHA-256: `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`
- Historical, unsubmitted PR body: [h1-pr-body.md](h1-pr-body.md)

## Upstream events

Our parent reduction [PR #36556](https://github.com/lefttosolve2/open-math-agents/pull/36556) **merged on 28 November 2026 at 19:45:18 UTC**, in commit `a5f2b45ce9ab7fc2b1bb9e1476c79e01b18df9a6`. The H1 target is now registered upstream; waiting for that parent is no longer a submission prerequisite.

**PatrikCarvalho's [PR #50426](https://github.com/lefttosolve2/open-math-agents/pull/50426) is the first merged upstream proof of this H1 target.** It was created on **29 November 2026 at 00:34:39 UTC** and merged at **02:18:53 UTC**, in commit `4c26278ec3a1270d1a32b8aed1f48172a290e59c`. The proof blob is `c9d3d8588c26fbcc3a9873186a8d90961e3721c6`.

The original source and its successful independent [checker run 46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075) remain preserved in [verification/](../verification/). That accepted run establishes the original proof's validity; it is not an upstream PR or a record of upstream first-solve credit.

## Current route: a shorter replacement

The new candidate is stored separately in [shorter/](../shorter/README.md), with its own [verification record](../shorter/verification.json). Under the upstream proof-length metric it measures **21,337 characters**, versus **30,916** for the proof merged by #50426, a reduction of **9,579 characters (30.98%)**.

**The shorter proof is verified and published.** [Its dedicated checker run 46275346413](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46275346413), job `141385229970`, returned `accepted` at **2026-11-29 14:59:49.6052620 UTC**. The axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`. The original CI files are preserved separately in [shorter/verification/](../shorter/verification/).

The replacement was submitted from this branch:

- Repository: `sunnyspot114514/open-math-agents`
- Branch: [`proof/a245211-count69-shorter`](https://github.com/sunnyspot114514/open-math-agents/tree/proof/a245211-count69-shorter)
- Head: `bb93801d3af62a87817a850fda2236ab904fc93f`
- Exact proof SHA-256: `aa3788d9202c6d8509fc7f9bfced624009303868bacbdbf8b1dc493f6c15b2fe`

**Submitted as [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364) at 2026-11-30 06:37:14 UTC (14:37:14 Beijing time). The PR is open, its [upstream check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582) is in progress, and it has not merged.** The earlier independent accepted verdict is separate from the running upstream check. The PR was created by `sunnyspot114514` using the computer-side GitHub CLI through Devspace. It targets `main` and changes exactly one proof file. The [shorter PR body](../shorter/PR_BODY.md) is the submitted body; #50426 remains credited as the first merged proof.

The earlier attempt on **29 November 2026 (UTC)** was blocked by HTTP 403 from the GitHub integration and HTTP 502 from the browser comparison page. These are historical errors from before the successful creation of #141364.

The original branch and `h1-pr-body.md` above are historical records. They should not be reused as a new-proof submission for a target that is already solved. The original proof, original verifier artifacts, and original hashes are not replaced by the shorter candidate. The completed independent checker verdict is recorded in the separate shorter verification record. The replacement PR number, URL, creation time, and running upstream check are now recorded. The upstream checker verdict and merge fields remain unset until those events occur; the independent acceptance is not an upstream verdict.

On 30 November 2026 (Beijing time), the prepared branch was rebased on upstream `d9b85b635f12e0821974482733bbaa4d80af7106` without changing the proof blob. Computer-side GitHub CLI authentication succeeded, but the creation endpoints returned server errors (HTTP 504 / 502). At **2026-11-29 22:10:38 UTC (30 November, 06:10:38 Beijing time)**, an exact-head lookup was still empty. That was the state at the earlier failed attempt, before #141364 was created. The detailed retry record is in [shorter/verification.json](../shorter/verification.json).
