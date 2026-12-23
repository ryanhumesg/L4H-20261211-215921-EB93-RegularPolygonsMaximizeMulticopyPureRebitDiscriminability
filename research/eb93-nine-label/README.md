# EB93 research checkpoint for nine labels

For every positive integer $k$, the regular nonagon attains optimal uniform-prior discrimination of nine pure real qubits supplied in $k$ copies, over arbitrary physical real joint POVMs. Competitors may have repeated states or singular tensor Gram matrices.

This is an **analytic and exact-integer-arithmetic result for $N=9$**. The universal all-label EB93 target remains open. This checkpoint contains no Lean proof or site-verifier result. The separate five-label Lean package has its own scope and evidence.

[Original source, arXiv:2604.26927v3 §8.2 and §12 Question 2](https://arxiv.org/html/2604.26927v3#S8.SS2) · [Frozen target at revision c4d611035bc0738f40f333c2651faddddc4c1f15](https://github.com/lean4human/L4H-20261211-215921-EB93-RegularPolygonsMaximizeMulticopyPureRebitDiscriminability/blob/c4d611035bc0738f40f333c2651faddddc4c1f15/lean/targets/proposition/Target.lean)

| Copies | Mathematical proof |
|---|---|
| 1–8 | [Analytic Fourier occupation bound and attaining measurement](evidence/site-focus/eb93-nine-final.NXO1PWMG/low-copies.md) |
| 9 | [Exact cover of the original chart and all 21 residual roots, with empty final ledger](evidence/site-focus/eb93-nine-final.NXO1PWMG/report.md) |
| 10–16 | Exact global covers with analytic small-gap exclusion and local estimates |
| 17–89 | Exact scalar bounds in the signed-Gram analytic comparison |
| 90 and above | Exact base inequalities and monotone analytic tail for both parities |

[Complete case assembly](evidence/site-focus/eb93-nine-final.NXO1PWMG/all-nine-copies.md) · [Dependencies and provenance](DEPENDENCIES.md)

## Reproduce from source

Requirements are a recent Rust compiler (tested using 1.100.0), a POSIX shell, awk, shasum with SHA-256, GNU tar or libarchive tar for extracting the payload, and standard Unix utilities. Cargo and Lean are not used.

To access the linked evidence and run the source-only checker, extract the payload in this directory:

~~~sh
shasum -a 256 -c ARCHIVE-SHA256SUMS
tar -xzf eb93-nine-replay.tar.gz
/bin/sh verify.sh
~~~

The extracted entrypoint checks all replay-input hashes. It builds the exact checkers from source, runs the stored certificate streams, and compares intermediate ledgers byte-for-byte. It writes receipts into new local directories. The first mode ends with `PASS complete deterministic exact replay of original chart and all 21 residual roots` and a zero-byte final ledger. The second ends with `PASS k=10..89 exact certificates and analytic tail base k=90`. Both must exit zero. Certificate generation and floating-point search are outside the replay.

The original local run completed both modes with exit zero and all 61 component exits zero. Build and replay times for the original runs are in ORIGINAL-RECEIPTS.tsv. The replay validates the nine-label finite evidence. The analytic inequalities and the cited lower-label results in DEPENDENCIES.md are the mathematical proof around those checks.
