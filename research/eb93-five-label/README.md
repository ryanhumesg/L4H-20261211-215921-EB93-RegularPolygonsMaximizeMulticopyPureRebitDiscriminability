# EB93 with five labels

This research checkpoint proves that the regular pentagon maximizes minimum-error discrimination success for five equiprobable pure rebits and every positive number of copies. It covers all real joint POVMs in the [original frozen EB93 definition](https://github.com/lean4human/L4H-20261211-215921-EB93-RegularPolygonsMaximizeMulticopyPureRebitDiscriminability/blob/c4d611035bc0738f40f333c2651faddddc4c1f15/lean/targets/proposition/Target.lean), including repeated inputs. The all-label EB93 question remains open.

The standalone target fixes the number of labels at five. The root declaration is [wishpool_solution](lean/proofs/proposition/Solution.lean). The [main helper](lean/proofs/proposition/Modules/AllFiveCopies.lean) also proves the exact success value, the square of the regular Gram square-root trace divided by $25$, and supplies an attaining measurement. The proof uses signed cyclic Gram averaging, exact small-copy comparisons and a uniform large-copy estimate. The original work by Kvashchuk, Chernyshova, Porto, Ohst, Vieira and Quintino supplies the problem and the design theorem for $k\le4$. The trine analysis by wanghuan-520 gave useful public context for the weighted discrimination representation and covers $N=3$. This checkpoint's contribution is the complete and formalized $N=5$ case. [Original paper, Theorem 8.2 and Question 2](https://arxiv.org/pdf/2604.26927v3#page=21) · [Three-label discussion](https://github.com/lean4human/L4H-20261211-215921-EB93-RegularPolygonsMaximizeMulticopyPureRebitDiscriminability/issues/2)

The [independent import audit](receipts/import-audit.txt) records the root declaration and standard axioms `propext`, `Classical.choice` and `Quot.sound`. Local validation used Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The proof and the original frozen topic are separate scopes, so this checkpoint carries no upstream proof verdict.

## Replay

From this directory, use that pinned Lean and installed Mathlib objects on `LEAN_PATH`. The [helper order](receipts/helper-order) is a topological order. The commands below create fresh proof objects in a temporary directory.

~~~sh
set -eu
objects=$(mktemp -d)
export LEAN_PATH="$objects:$LEAN_PATH"

check() {
    root=$1
    shift
    lean --root="$root" -j1 --trust=0 -DwarningAsError=true -DElab.async=false "$@"
}

check "$PWD/lean/targets/proposition" -o "$objects/Target.olean" lean/targets/proposition/Target.lean
while IFS= read -r name; do
    check "$PWD/lean/proofs/proposition/Modules" -o "$objects/$name.olean" "lean/proofs/proposition/Modules/$name.lean"
done < receipts/helper-order
check "$PWD/lean/proofs/proposition" -o "$objects/Solution.olean" lean/proofs/proposition/Solution.lean
check "$PWD" -o "$objects/ImportAudit.olean" ImportAudit.lean
~~~

The first isolated replay exposed a previously transitive trigonometric dependency in `GapCalculus`. The checked copy declares the dependency directly and continued from a verified fresh prefix. The final independent import's maximum resident set on the original host was 5.84 GB. The [SHA-256 manifest](SHA256SUMS) pins the sources and recorded audit.
