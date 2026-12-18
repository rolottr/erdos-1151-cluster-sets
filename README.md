# Finite cluster sets for Chebyshev-root interpolation

This repository machine-checks the fixed-point classification of finite cluster sets for Chebyshev-root interpolation in [Erdős problem 1151](https://www.erdosproblems.com/1151). The mathematical proof is [Chojecki’s, Theorem 1.1](https://www.ulam.ai/research/erdos1151.pdf). This Lean development verifies Chojecki’s fixed-point classification of finite real cluster sets for closed targets in [−1,1], combining Allen Hart’s Lean proof for nonempty targets, Peilin Liu’s Lean proof of strong divergence at odd-denominator points, and a Lean proof of necessity. Liu’s project by itself already proves the historical specified-point version of the problem in Lean (its theorem `erdos_1151_polynomial`: at every point cos(*p*π/*q*) with *q* odd, every closed target in [−1,1] occurs, the empty set included), so the row “Historical specified point” in the table below is not new here. The pinned proof sources are [Hart’s project, `c5ecf63`](https://github.com/AllenGrahamHart/FormalConjectures-Bench/tree/c5ecf630e05c25e25c9d65d9e2065139b86ece7a/formalizations/erdos1151) and [Liu’s project, `bbc4702`](https://github.com/peilinliu66-dev/jsp956-erdos1151-formalization/tree/bbc47020388df1615b4d5e57e08ff5a9f5b21524). New here are the Lean proof of the remaining direction and the assembly into one theorem.

**preliminary: statements checked separately, wording review may follow**

## Theorem Statement

The declarations are in the namespace `Erdos1151`. Here `SpaceI` is the closed interval [−1, 1], and `SpaceFun` consists of continuous real-valued functions on that interval. Row *n* interpolates at all *n* roots of the Chebyshev polynomial of the first kind by a polynomial of degree at most *n* − 1. The cluster set consists of finite real subsequential limits of the interpolated values as the positive row number tends to infinity.

```lean
theorem erdos_1151_classification (x : SpaceI) {A : Set ℝ}
    (hclosed : IsClosed A) (hsub : A ⊆ SpaceI) :
    (∃ f : SpaceFun, clusterSet (fun m => chebLagEval x f m.succ) = A) ↔
      A.Nonempty ∨ ∃ p q : ℕ, Odd q ∧ (x:ℝ) = Real.cos (p * Real.pi / q)
```

At any fixed point *x*, a closed subset *A* of [−1, 1] occurs as the cluster set of some continuous function exactly when *A* is nonempty or arccos(*x*)/π is rational with odd reduced denominator.

```lean
theorem erdos_1151_empty_iff (x : SpaceI) : Realizes x ∅ ↔ OddRational x
```

At a fixed point *x*, a continuous function can have an empty cluster set exactly when arccos(*x*)/π is rational with odd reduced denominator.

## Readings of the question

In the table, a target is a closed subset of [−1, 1]. Each theorem name is in `Erdos1151`.

| Reading | Answer | Lean theorem |
|---|---|---|
| Arbitrary fixed point, empty target allowed | At a prescribed point x, every closed target in [−1,1] occurs exactly when arccos(x)/π is rational with odd reduced denominator; at x = 0 the empty target is impossible. | `classification_reduced_denominator`, `empty_not_realized_at_zero`, `not_all_fixed_points_all_targets` |
| Arbitrary fixed point, nonempty target | Every nonempty closed target in [−1,1] is the finite cluster set of a suitable continuous function’s interpolation values at any prescribed point of the interval. | `arbitrary_fixed_point_nonempty` |
| Historical specified point | At x = cos(pπ/q) for positive odd p and q, every closed target in [−1,1], including the empty set, occurs. | `historical_odd_point` |
| Evaluation point may be chosen | The evaluation point x = 1 works for every closed target in [−1,1], with a separate continuous function allowed for each target. | `endpoint_one_all_targets`, `exists_point_all_targets` |
| One function at all points | The closed target {−1,1} cannot be the finite cluster set at every point of [−1,1] for a single continuous function. | `no_common_two_point_target` |
| Prescribed set of evaluation points | The whole interval is the only closed set that can occur as the set of points admitting a finite cluster value, and every constant function attains it. | `closed_domain_of_clusters`, `constant_domain_of_clusters` |

The common-function counterexample refutes the universal assertion using one target. The other common targets and the possible nonclosed domains are not classified here. The function-space reading in §7.3 of the manuscript is also outside these theorems. It concerns limits of polynomials in a specified topology. Empty finite cluster sets express divergence in absolute value, with no prescribed sign.

<details>
<summary>Statements of all 13 reading theorems</summary>

Write I = [−1, 1], Cₓ(f) for the finite cluster set at x, and D(f) for the set of points x with Cₓ(f) nonempty.

| Theorem | Statement |
|---|---|
| `empty_not_realized_at_zero` | Every f has a finite cluster value at x = 0. |
| `not_all_fixed_points_all_targets` | The assertion “for every x in I and every target A there exists f with Cₓ(f) = A” is false. |
| `arbitrary_fixed_point_nonempty` | For each x in I and each nonempty target A, some f satisfies Cₓ(f) = A. |
| `historical_odd_point` | For positive odd p and q, every target is Cₓ(f) for some f at x = cos(pπ/q). |
| `endpoint_one_all_targets` | At x = 1, every target, including ∅, is C₁(f) for some f. |
| `exists_point_all_targets` | There is a single x in I such that for every target A there is an f with Cₓ(f) = A. |
| `oddRational_iff_arccos_den` | For x in I, an odd-denominator cosine representation exists exactly when arccos(x)/π is rational with odd reduced denominator. |
| `classification_reduced_denominator` | For each x and target A, some f has Cₓ(f) = A iff A is nonempty or arccos(x)/π is rational with odd reduced denominator. |
| `dense_nonexceptional_points` | Points in I with no odd-denominator cosine representation form a dense subset of I. |
| `no_common_two_point_target` | No single f satisfies Cₓ(f) = {−1,1} at every x in I. |
| `domain_of_clusters_dense` | For every f, D(f) is dense in I. |
| `closed_domain_of_clusters` | If D(f) is closed in the subtype I, then D(f) = I. |
| `constant_domain_of_clusters` | For every real c, the constant function f ≡ c satisfies D(f) = I. |

</details>

## Proof Overview

At every point outside the odd-denominator case, every continuous function *f* has *f*(*x*) as a cluster value. For rational angles of even reduced denominator, the point is an interpolation node in infinitely many rows. For irrational angles, rational approximation gives a subsequence close enough to a node for the interpolation functionals to be uniformly bounded. Polynomial reproduction and density then give convergence along that subsequence. The assembly uses Hart for nonempty targets and Liu’s absolute divergence for the exceptional points. A polynomial identity relates the two interpolation operators, and shifting the starting row preserves finite cluster values.

This is a formalization of an existing mathematical proof. The catalogue lists the problem as open and its [page](https://www.erdosproblems.com/1151) asks how to quantify *x*. Any change of status is the editors’ decision.

We found no earlier machine check of the remaining direction in the [Formal Conjectures issue](https://github.com/google-deepmind/formal-conjectures/issues/1981) and [PR discussion](https://github.com/google-deepmind/formal-conjectures/pull/3978), the [problem forum](https://www.erdosproblems.com/forum/thread/1151), the [Palomar recent feed](https://data.palomar-registry.org/recent.json) and [results index](https://data.palomar-registry.org/api/v1/results?q=1151), GitHub code searches for the problem number, Chebyshev interpolation and the named declarations, or the [Left to Solve listing](https://lefttosolve.com/p/erdos-1151). That listing assumes a nonempty target and odd numerator and denominator.

## Repository Structure

| Path | Purpose |
|---|---|
| `Necessity.lean` | Mathlib-only Lake target, including the forced cluster theorem and the logarithmic Lebesgue bound |
| `Erdos1151/Classification.lean` | Licensed interpolation definitions and elementary reduction lemmas |
| `Erdos1151/{Forced,HalfApprox,NearNode,Necessity,NodeHits}.lean` | Exact and approximate node subsequences, bounded interpolation and necessity |
| `Erdos1151/{CardinalBasis,Lebesgue,EvaluationBound}.lean` | Cardinal-weight formula from Mathlib, harmonic estimate and evaluation bound |
| `Erdos1151/{EmptyIff,Main}.lean` | Operator identification and assembly |
| `Erdos1151/Readings*.lean` | Reduced-denominator form and the quantifier readings above |
| `Erdos1151.lean`, `Audit.lean` | Full library and axioms of every public proof declaration |
| `scripts/check_bounds.py` | Optional numerical sample of cardinal weights, separate from the kernel checks |
| `scripts/`, `verify.sh`, `verify-upstream.sh` | Pinned source preparation, axiom checks and the separate upstream builds |

## Verification

Requires Git, Bash, Python 3.9 or later and [elan](https://leanprover-community.github.io/get_started.html). Lean is pinned to 4.34.1 and Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the project root run

```sh
./verify.sh
```

The script obtains the Mathlib cache if needed, builds `Necessity` before fetching either external proof, prepares and builds the full library, checks the public declarations against the pinned source signatures in `StatementChecks.lean`, and prints `VERIFY_OK` after the axiom audit. Allow about five minutes with a prebuilt Mathlib. Initial toolchain and cache downloads take additional time. The two main theorems each depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The audit checks that all public theorems use only these axioms. To build just the independent target, run `lake exe cache get` followed by `lake build Necessity`.

The verifier pins 5 Hart and 22 Liu source files by Git blob digest before changing the local build copies. The edits below use line numbers in the pinned originals.

| Upstream file | Line | Compatibility change |
|---|---:|---|
| Hart, Basic | 1 | Import Mathlib in place of the Formal Conjectures import bundle. |
| Hart, Basic | 652 | Update the restriction API name to `Set.domRestrict` in a local proof step. |
| Hart, Basic | 952 | Unfold `IsNodeRow` in simplification. |
| Hart, Abstract | 50 | Use the current constant-over-divergent limit lemma. |
| Hart, Spike | 3780 | Make the definitional simplification step optional. |
| Liu, PrimitiveCounting | 136 | Apply the current finite-product inequality lemma. |
| Liu, internal module imports | Import lines only | Prefix module paths with `Liu.` so the two libraries can coexist. Lean declaration names are preserved. |

These edits affect imports and proof steps only. The public theorem statements are unchanged. To build and inspect the original proofs with their own Lean and Mathlib versions, run

```sh
./verify-upstream.sh
```

That script makes temporary checkouts, supplies Hart’s pinned Formal Conjectures dependency, builds both upstream projects without editing their Lean files, and prints the final theorem types and axiom lists. Its downloads and builds are separate from the common-version verification.

## Provenance & AI Assistance

Authored and maintained by Nicolas Fernando Martini. AI assistants contributed to the Lean formalization, proof review, checks and package preparation. The mathematical argument and the two earlier Lean proofs are credited above.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The small definitions in `Erdos1151/Classification.lean` retain the Formal Conjectures Authors’ copyright and Apache-2.0 notice from [PR 3978](https://github.com/google-deepmind/formal-conjectures/blob/be8f760bd6a866640dd11a9981d577d2e32f45f7/FormalConjectures/ErdosProblems/1151.lean). The corresponding Apache licence text is in `LICENSE-Apache-2.0`. Hart’s and Liu’s separate proof projects carry no licence at the pinned revisions. This package fetches them for local builds and does not redistribute their files.
