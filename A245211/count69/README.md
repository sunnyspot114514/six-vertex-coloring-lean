# A245211: the squarefree 69-prime-factor case

[Detailed explanation in Chinese](README.zh-CN.md).

This directory provides Lean source for the exact statement

```lean
∀ n : ℕ, Squarefree n → n.primeFactors.card = 69 →
  OeisA245211.a n ≠ n
```

**The statement covers every squarefree integer with exactly 69 distinct prime factors, with no upper bound on n.** The finite check enumerates factor positions after a mathematical reduction.

**The original 53,565-byte proof is verified by the Lean kernel.** The exact assembled proof and its reduction both received `accepted` from the unmodified upstream checker in [CI run 46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075), at source commit `208c47fda240af2659e548572dd53886d69f3827`. The H1 verdict was logged on **28 November 2026 at 17:11:23.6258135 UTC** (**29 November at 01:11:23.6258135 Beijing time**). Both axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; the original 1800-second per-file limit was retained. [Verification record](verification/verification.json) and all six original CI artifact files are preserved in [verification/](verification/).

## Argument and coverage

We reuse the prime-cycle, allocation, checker-soundness, and projection modules already used for the [65-factor case](../count65/README.zh-CN.md). The existing structural reduction turns a hypothetical fixed point into a cyclic system

$$
2p_{i+1}+1=d_i p_i,\qquad p_i>2^{68},\qquad
\prod_i d_i=2^{69}+1
=3\cdot3\cdot139\cdot2796203\cdot168749965921.
$$

Both occurrences of 3 remain separately labelled factors. Arbitrary factors may share a position, including the two 3s. A proved simultaneous rotation fixes the first labelled 3 at position 0; the remaining positions `(a,b,c,d)` range independently over `0,…,68`. No distinctness or ordering assumption removes cases.

The closing identity forces the initial residue of the cycle. Every real cycle prime is larger than each checked modulus, so a forced zero residue is impossible. Projection removes only factors congruent to 1 modulo the current modulus; their positions are fully restored when needed later.

## Two certificates and attribution

**dot supplied the 69-factor direction and the modulo-5, 7, 11, 13 exclusion report.** Our independent arithmetic reproduction gives:

| Route | Exact counts |
|---|---|
| dot's route, independently reproduced | 412 projected survivors modulo 5; 28,428 full assignments after restoring the last position; then 3,547 → 14 → 0 modulo 7, 11, 13 |
| Short route used in the new Lean source | 3 pairs modulo 3; 2 triples modulo 5; 138 full assignments; then 4 → 0 modulo 7, 11 |

The short route leaves `(a,c)=(0,1),(1,2),(68,1)` modulo 3, then `(a,b,c)=(1,4,2),(68,3,1)` modulo 5. [Finite69.lean](Finite69.lean) expresses the exhaustive classifications and final contradictions using `decide +kernel`; the Python output is not a proof assumption. [Count69Main.lean](Count69Main.lean) connects these certificates to the shared structural theorems.

The 38-bit factor `168749965921` uses a Mathlib Lucas primality certificate with witness 17 and

$$
168749965921-1=2^5\cdot3\cdot5\cdot23\cdot15285323.
$$

The source checks the factor primalities and modular exponentiation conditions with `norm_num`, `reduce_mod_char`, and kernel decision proofs for the final closed residue inequalities.

ChatGPT assisted sunnyspot114514 with the independent reproduction, shorter certificate, and new Lean source. We did not receive dot's original script. The prime-cycle idea and upstream R2 framework are existing work, whose attribution is preserved in the [65-factor documentation](../count65/README.zh-CN.md#依赖与已有工作); no first-discovery claim is made.

## Scope and files

The [new reduction](reductions/OeisA245211.conjecture.R2.H3.R1.H2.R1.lean) separates this exact case as `R2.H3.R1.H2.R1.H1`. Its remaining H2 concerns odd, non-prime-power factor counts at least 75: 67, 71, and 73 are prime, the intervening even counts are excluded, and the new H1 handles 69. This does not settle the remaining H2, H3, or the full conjecture.

The [assembled H1 source](proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean) targets the exact upstream statement. To reproduce the arithmetic and assemble the submission, run from the repository root:

```bash
python3 A245211/count69/check69_certificate.py
python3 A245211/count69/audit_count69.py
python3 A245211/count69/assemble_count69.py
```

The [original audit report](audit_count69.json) preserves both computational routes and its historical verification status. Running these scripts does not establish Lean acceptance. The original reduction and H1 have separate completed checker verdicts. Upstream registration of the reduction was completed by the merge of #36556; the exact H1 target was subsequently solved upstream by #50426, as recorded below.

## Exact file and upstream submission

- Proof: **53,565 bytes**, SHA-256 `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`.
- Reduction: **1,413 bytes**, SHA-256 `f604a6f8e3c50212d9e9ceac188613018cc03737a8f9f7af30bb205eb32b91f5`.
- The [count69 workflow](../../.github/workflows/a245211-count69.yml) reassembles the tracked proof byte-for-byte, applies the original linter, checks both submissions, and uploads the original verdicts and hash manifest.
- Parent reduction [PR #36556](https://github.com/lefttosolve2/open-math-agents/pull/36556) was opened at **17:05:50 UTC on 28 November 2026**, passed the independent upstream check at **17:10:11.7985164 UTC**, and merged at **19:45:18 UTC**. The merge commit is `a5f2b45ce9ab7fc2b1bb9e1476c79e01b18df9a6`; the reduction blob is `66162bd30ab17e9be11f098a6e73d970391315ca`.
- The original 53,565-byte H1 proof was verified and published in this repository, but **was not submitted as an upstream PR**. Its archived [prepared branch and draft body](submission/README.md) document that preparation, not a completed submission.
- **PatrikCarvalho's [PR #50426](https://github.com/lefttosolve2/open-math-agents/pull/50426) is the first merged upstream proof of this H1 target.** It was created at **2026-11-29 00:34:39 UTC** and merged at **02:18:53 UTC**, with merge commit `4c26278ec3a1270d1a32b8aed1f48172a290e59c` and proof blob `c9d3d8588c26fbcc3a9873186a8d90961e3721c6`.

### Verification and upstream chronology

| Event | UTC time | Beijing time |
|---|---|---|
| Original proof accepted by the unmodified checker in this repository | 2026-11-28 17:11:23.6258135 | 2026-11-29 01:11:23.6258135 |
| Our parent reduction #36556 merged upstream | 2026-11-28 19:45:18 | 2026-11-29 03:45:18 |
| PatrikCarvalho opened proof PR #50426 | 2026-11-29 00:34:39 | 2026-11-29 08:34:39 |
| Proof PR #50426 merged upstream | 2026-11-29 02:18:53 | 2026-11-29 10:18:53 |

These records distinguish a successful proof check from an upstream submission or merge. The original verification remains valid for its recorded bytes; upstream first-solve credit for this H1 leaf belongs to #50426. The remaining H2 is still outside the result proved here.

### Separate shorter replacement candidate

The candidate in [shorter/](shorter/README.md) is intended as a **shorter replacement of the already-solved upstream H1 proof**. It does not reopen or newly solve that target. The upstream length metric, which removes comments and whitespace, gives **21,337 characters**, compared with **30,916** for the proof merged by #50426: a reduction of **9,579 characters (30.98%)**.

The shorter proof simplifies the modular position test to its forced starting residue and cyclic walk, removes the early-rejection machinery and the proofs needed only for that machinery, and removes unused generic lemmas. The finite certificates were rechecked under the new test definition. **[CI run 46275346413](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46275346413) returned `accepted` at 2026-11-29 14:59:49.6052620 UTC**, with only `propext`, `Classical.choice`, and `Quot.sound`.

The verified shorter source and its separate [verification record](shorter/verification.json) are published under `shorter/`. **Submitted as [PR #141364](https://github.com/lefttosolve2/open-math-agents/pull/141364) at 2026-11-30 06:37:14 UTC (14:37:14 Beijing time). The PR is open, its [upstream check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46367638582) is in progress, and it has not merged.** The earlier independent accepted verdict is separate from the running upstream check. The author is `sunnyspot114514`; the head is `bb93801d3af62a87817a850fda2236ab904fc93f`, targeting `main`. The PR changes exactly one proof file, still blob `f46fe8e3333e38c6bb2bbed2d31354a51baf9046`. The original 53,565-byte proof, original assembler, and six original CI artifacts retain their original content and hashes.
