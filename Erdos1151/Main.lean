/- Verification of Chojecki’s proof of Erdős #1151. Nonempty realization is Hart's theorem.
Dependency: AllenGrahamHart/FormalConjectures-Bench, c5ecf630e05c25e25c9d65d9e2065139b86ece7a.
No license declared in that repository. Imported as a separate build dependency. -/
import Erdos1151.EmptyIff
import Erdos1151Formalization.Main

namespace Erdos1151

/-- Chojecki's Theorem 1.1 at an arbitrary fixed evaluation point. -/
theorem erdos_1151_classification (x : SpaceI) {A : Set ℝ}
    (hclosed : IsClosed A) (hsub : A ⊆ SpaceI) :
    (∃ f : SpaceFun, clusterSet (fun m => chebLagEval x f m.succ) = A) ↔
      A.Nonempty ∨ ∃ p q : ℕ, Odd q ∧ (x:ℝ) = Real.cos (p * Real.pi / q) := by
  apply erdos_1151_classification_of_cases hclosed hsub _ (erdos_1151_empty_iff x)
  intro B hc hs hn
  exact Erdos1151Formalization.erdos1151_nonempty_fixed_point x.property hc hn hs

#print axioms erdos_1151_classification
end Erdos1151
