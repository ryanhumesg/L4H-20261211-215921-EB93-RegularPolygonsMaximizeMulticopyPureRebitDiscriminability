# Mathematical and replay dependencies

The original target is Lean4Human EB93, admission revision c4d611035bc0738f40f333c2651faddddc4c1f15. The target is retained as a textual specification; replay never imports it. The primary source is Kvashchuk, Chernyshova, Porto, Ohst, Vieira and Quintino, [arXiv:2604.26927v3, Theorem 8.2](https://arxiv.org/html/2604.26927v3#S8.SS2) and [§12, Question 2](https://arxiv.org/html/2604.26927v3#S12).

## Analytic inputs and prior exact proofs

The nine-label exact checkers consume upper bounds for fewer labels at the **same** copy count via the edge-merge forest inequality. Each deleted label transfers its effect to its parent, with loss bounded by the rank-two binary test. These bounds are documented in the [original nine-copy report](evidence/site-focus/eb93-nine-nine.n0YMU2fS/report.md). Sizes 1–3 use the trivial optimal-success upper bound one. Sizes 4–8 use the actual uniform-prior optimum.

| Labels | Input for $9\le k\le16$ | Evidence in this bundle |
|---:|---|---|
| 4 | Square at all copy counts | [Analytic proof](evidence/site-focus/eb93-rebit-next/four-state-proof.md). The separate historical Lean links in that note are background; the analytic derivation is in the note. |
| 5 | Pentagon $9\le k\le13$, then analytic tail $k\ge14$ | [Finite residual argument and checker](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/five-all-copies.md) and [tail](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/five-state-large-copy-proof.md). |
| 6 | Hexagon $9\le k\le16$ | [Six-label scalar proof](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/six-eight-plus.md), including its finite exact checker. |
| 7 | Heptagon $9\le k\le12$ tree and $13\le k\le16$ scalar | [Trees](evidence/site-focus/eb93-seven-next.05Y38UWm/report.md) and [scalar residual proof](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/seven-thirteen-plus.md). |
| 8 | Octagon $9\le k\le12$ tree and $13\le k\le16$ scalar | [Nine copies](evidence/site-focus/eb93-eight-global.Ar9qndJ0/report.md), [other trees](evidence/site-focus/eb93-eight-next.828K8hx6/report.md), and [scalar continuation](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/eight-thirteen-plus.md). |

The same bundle includes the [fixed-label signed Gram and attainment proof](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/fixed-label-large-copy-proof.md), the [shorter-arc tail](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/quadratic-log-copy-threshold.md), and the [fixed nine-label scalar proof](evidence/gmad-coherence-audit.Xt76zCNi/site-research-batch/eb93/nine-seventeen-plus.md). The nine-label $k\ge90$ tail is stronger at fixed $N=9$ than the general logarithmic sufficient bound. The [later general refinement](evidence/site-focus/eb93-nine-ten.WW0H9OVk/threshold-one-third.md) is included for provenance and is unnecessary for completeness of the fixed-nine proof.

The scripts have no Cargo or Lean dependency. Rust standard-library code and integer interval primitives from the historical five-state **Rust** checker are shared. The optional command `/bin/sh dependency-replay.sh` reruns the cited lower-label numerical certificates with the same exact arithmetic. It does not reprove the analytic inequalities and is not needed to replay the nine-label streams. Historical references in the copied reports to other copy counts or Lean sources are contextual. This checkpoint's proof and executable dependencies are specified above.

Source and certificate bytes derive from the pinned exact local evidence; SHA-256 digests are in EXACT-INPUT-SHA256SUMS. Reports retain mathematical authors and original proof/replay roles as recorded in those reports. The original topic license at the target revision is reproduced in LICENSE.target for the frozen target. No license is newly asserted for materials outside that repository.
