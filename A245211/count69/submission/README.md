# Prepared upstream H1 submission

The complete proof is verified and published. Its upstream leaf submission is prepared on:

- Repository: `sunnyspot114514/open-math-agents`
- Branch: `proof/a245211-h3-r1-h2-r1-h1`
- Proof commit: `bd534ee474a82de11222f51e5aa1b34a327abbbd`
- Parent reduction commit: `8e63f49eb9f9116ff40d1b3e71d640c644066d79`
- Exact file: `proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H1.lean`
- Draft PR body: [h1-pr-body.md](h1-pr-body.md)

At publication, parent reduction [PR #36556](https://github.com/lefttosolve2/open-math-agents/pull/36556) has passed the upstream checker and is waiting for the upstream merger. The upstream checker requires that parent to be registered on main before accepting a proof of its new H1 target. No H1 pull request has been opened yet.

Once #36556 is actually merged, inspect the branch comparison against current upstream main and confirm that the PR adds exactly the proof file above. If the upstream parent was merged by squash rather than preserving its head commit, recreate the proof commit on current main so the comparison remains one new file. Keep the proof bytes unchanged: SHA-256 `5d4dd926cdd80c339af4dc7fc3c70475e997bb600592a3d420b21611154be7f5`.

With the prepared body in a local checkout of the results repository, the submission command is:

```bash
gh pr create \
  --repo lefttosolve2/open-math-agents \
  --base main \
  --head sunnyspot114514:proof/a245211-h3-r1-h2-r1-h1 \
  --title OeisA245211.conjecture.R2.H3.R1.H2.R1.H1 \
  --body-file A245211/count69/submission/h1-pr-body.md
```

After submission, record the actual PR number, creation time and upstream checker result in [verification.json](../verification/verification.json). The successful independent checker run is [46168864075](https://github.com/sunnyspot114514/six-vertex-coloring-lean/actions/runs/46168864075).
