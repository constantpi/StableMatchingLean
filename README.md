# StableMatchingLean

## Overview

StableMatchingLean is a Lean 4 and Mathlib library for the classical stable
marriage problem. An instance has equally many men and women, and each person
strictly ranks every member of the other side. The library provides reusable
definitions, algorithms, and theorems for research on stable matchings.

## Formalized Results

- **Foundations.** The library defines strict and weak preferences, perfect
  matchings as bijections, and stability as the absence of blocking pairs.
  [Preferences](StableMatching/Basic/Preference.lean) ·
  [Matchings](StableMatching/Basic/Matching.lean) ·
  [Stability](StableMatching/Basic/Stability.lean)
- **Gale–Shapley.** The men-proposing algorithm terminates and returns the
  men-optimal stable matching, proving existence for every instance; swapping
  roles yields the women-optimal stable matching.
  [Termination](StableMatching/Algorithm/GaleShapley/Termination.lean) ·
  [Stable output](StableMatching/Algorithm/GaleShapley/StableOutput.lean) ·
  [Optimality](StableMatching/Algorithm/GaleShapley/Optimality.lean)
- **Lattice of stable matchings.** The stable matchings form a finite
  distributive lattice. The meet and join choose pointwise the better and worse
  partners for the men, respectively.
  [Meet and join](StableMatching/Lattice/Lattice.lean) ·
  [Distributivity](StableMatching/Lattice/Distributive.lean) ·
  [Least and greatest elements](StableMatching/Lattice/Finite.lean)
- **Rotations and the Birkhoff representation.** Eliminating an exposed
  rotation gives a cover in the stable matching lattice, and every cover arises
  this way. Rotations are classes of covers with the same pre-elimination
  pairs. They form a finite poset, and the stable matching lattice is
  order-isomorphic to its lower sets. The rotations involving any given man
  form a chain.
  [Exposed rotations and covers](StableMatching/Rotation/DefEquality.lean) ·
  [Rotation classes](StableMatching/Rotation/Equiv.lean) ·
  [Rotation order and chains](StableMatching/Rotation/Order.lean) ·
  [Lower sets](StableMatching/Rotation/Birkhoff.lean)
- **Rotation elimination sequences.** For nested lower sets `D ⊆ E`, legal
  elimination sequences between the corresponding stable matchings are
  exactly the linear extensions of the induced order on `E \ D`. Reversing
  such a sequence gives a legal sequence of undo steps back to the starting
  matching. [Elimination and undo sequences](StableMatching/Rotation/Execution.lean)
- **Computable rotation poset and core algorithms.** The library provides
  computable polynomial-time algorithms for finding exposed rotations and
  elimination sequences between comparable stable matchings, constructing the
  rotation poset via Gusfield's Type 1 / Type 2 edges with precomputed O(1)
  order queries and an `OrderIso` to `Rotation smp`, converting between
  computable downsets and stable matchings, deciding and listing stable and
  fixed pairs, and enumerating all stable matchings.
  [Elimination sequences](StableMatching/Rotation/EliminationSequence.lean) ·
  [Rotation graph](StableMatching/Rotation/RotationGraph.lean) ·
  [Computable poset](StableMatching/Rotation/ComputablePoset.lean) ·
  [Computable Birkhoff](StableMatching/Rotation/ComputableBirkhoff.lean) ·
  [Stable and fixed pairs](StableMatching/Rotation/StablePairs.lean) ·
  [Enumeration](StableMatching/Rotation/Enumeration.lean)
- **Submarkets and market combinations.** Given a reference stable matching,
  choose a set of men and their partners in that matching. Restricting stable
  matchings that agree with the reference outside the chosen men gives an
  injection into the stable matchings of the submarket. When two disjoint
  markets are combined and everyone ranks all potential partners from their
  own market ahead of those from the other market, the combined market has
  at least the product of the two original numbers of stable matchings.
  [Submarkets](StableMatching/Basic/Submarket.lean) ·
  [Disjoint markets](StableMatching/Basic/DisjointMarket.lean)

## Design

For `smp : SMP n`, the agent types `smp.Man` and `smp.Woman` are indexed by
the instance. Lean can therefore distinguish agents from different instances
even when the instances have the same size. Use these types with operations
such as `manRank m w` and `M.partnerOfMan m`. Rankings are represented
internally by permutations of `Fin n`, with smaller ranks indicating stronger
preferences. [Instance definitions](StableMatching/Basic/Instance.lean)

The notation `w₁ ≺[m] w₂` means that man `m` strictly prefers `w₁` to
`w₂`, and `w₁ ≼[m] w₂` allows equality. The same notation applies to a
woman's preferences over men. For stable matchings, `M ≤ N` means that every
man weakly prefers his partner in `M` to his partner in `N`. Thus the
least stable matching is men-optimal and the greatest is women-optimal.
[Preference notation](StableMatching/Basic/Preference.lean) ·
[Matching order](StableMatching/Lattice/Order.lean)

## Examples

Use `smp.galeShapley` to obtain a stable matching. The maps
`M.toRotationLowerSet` and `StableMatching.ofRotationLowerSet` convert between
stable matchings and lower sets of the rotation poset.

```lean
import StableMatching

open StableMatching
open StableMatching.SMP

example {n : ℕ} (smp : SMP n) : smp.StableMatching :=
  smp.galeShapley

example {n : ℕ} {smp : SMP n} (M : smp.StableMatching) :
    StableMatching.ofRotationLowerSet M.toRotationLowerSet = M := by
  simp
```

## Installation and Building

StableMatchingLean 0.3.0 uses Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The toolchain and dependency
are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean). With Git
and the Lean toolchain manager [Elan](https://github.com/leanprover/elan)
installed, clone the repository, fetch the cache, and build.

```bash
git clone https://github.com/constantpi/StableMatchingLean.git
cd StableMatchingLean
lake exe cache get
bash ./build.sh
```

`lake exe cache get` downloads precompiled Mathlib artifacts.
[build.sh](build.sh) runs the library build with Lake.

Run both verification checks from the repository root.

```bash
bash ./check-imports.sh
bash ./check-axioms.sh
```

The import check verifies that every Lean module under `StableMatching/`
is reachable from the root module. The axiom check builds the current sources,
looks for Lean's unfinished-proof warnings, and verifies that the library's
declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
For `example` commands, detection of unfinished proofs relies on Lean emitting
a warning. [GitHub Actions](.github/workflows/lean_action_ci.yml) runs both
checks automatically.

To use the library in another Lean project, use the same Lean toolchain and
add this dependency to your `lakefile.lean` after its `package` declaration.
The GitHub repository is `StableMatchingLean`, and the Lake package and root
Lean module are both named `StableMatching`.

```lean
require StableMatching from git
  "https://github.com/constantpi/StableMatchingLean.git" @ "<commit-sha>"
```

Replace `<commit-sha>` with the commit you want to use. You can also pin an
existing release tag for reproducibility. Run
`lake update` in your project, then use `import StableMatching` in your Lean
files and build with `lake build`.

## Project Structure

| Path | Contents |
| --- | --- |
| [`StableMatching.lean`](StableMatching.lean) | Root import for the library |
| [`StableMatching/Basic/`](StableMatching/Basic) | Instances, preferences, matchings, stability, and market constructions |
| [`StableMatching/Algorithm/GaleShapley/`](StableMatching/Algorithm/GaleShapley) | Gale–Shapley implementation and correctness proofs |
| [`StableMatching/Lattice/`](StableMatching/Lattice) | The stable matching order and lattice structure |
| [`StableMatching/Rotation/`](StableMatching/Rotation) | Exposed rotations, the rotation poset, and elimination sequences |
| [`StableMatching/Examples/`](StableMatching/Examples) | Small example instances |

## Citation

If you use this library in your research, please cite the paper below.

Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda (2026).
*A Sub-3ⁿ Upper Bound on the Number of Stable Matchings*.
arXiv preprint [arXiv:2611.06604](https://arxiv.org/abs/2611.06604) (cs.DS).

```bibtex
@article{kawarabayashi2026stable,
  author  = {Kawarabayashi, Ken-ichi and Wada, Hikaru and Yoneda, Masataka},
  title   = {A Sub-$3^n$ Upper Bound on the Number of Stable Matchings},
  journal = {arXiv preprint arXiv:2611.06604},
  year    = {2026},
  url     = {https://arxiv.org/abs/2611.06604}
}
```

See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.

## License

This project is licensed under the Apache License 2.0.
See the [LICENSE](LICENSE) file for details.
