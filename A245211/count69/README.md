# A245211: the squarefree 69-prime-factor case

[Detailed explanation in Chinese](README.zh-CN.md).

This directory provides Lean source for the exact statement

```lean
∀ n : ℕ, Squarefree n → n.primeFactors.card = 69 →
  OeisA245211.a n ≠ n
```

**The statement covers every squarefree integer with exactly 69 distinct prime factors, with no upper bound on n.** The finite check enumerates factor positions after a mathematical reduction.

**Verified by the Lean kernel.** The exact assembled proof and its reduction both received `accepted` from the unmodified upstream checker in [CI run 46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075), at source commit `208c47fda240af2659e548572dd53886d69f3827`. The H1 verdict was logged on **28 November 2026 at 17:11:23.6258135 UTC** (**29 November at 01:11:23.6258135 Beijing time**). Both axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; the original 1800-second per-file limit was retained. [Verification record](verification/verification.json) and all six original CI artifact files are preserved in [verification/](verification/).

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

The [original audit report](audit_count69.json) preserves both computational routes and its historical verification status. Running these scripts does not establish Lean acceptance. The reduction and H1 require separate completed checker verdicts, and upstream registration of the reduction must precede submission of its H1 leaf.

## Exact file and upstream submission

- Proof: **53,565 bytes**, SHA-256 `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`.
- Reduction: **1,413 bytes**, SHA-256 `f604a6f8e3c50212d9e9ceac188613018cc03737a8f9f7af30bb205eb32b91f5`.
- The [count69 workflow](../../.github/workflows/a245211-count69.yml) reassembles the tracked proof byte-for-byte, applies the original linter, checks both submissions, and uploads the original verdicts and hash manifest.
- Parent reduction [PR #36556](https://github.com/lefttosolve2/open-math-agents/pull/36556) was opened at **17:05:50 UTC on 28 November** and also passed the independent upstream check at **17:10:11.7985164 UTC**. Its merge is pending; the already-verified H1 proof is ready for submission after that parent is registered on main.
