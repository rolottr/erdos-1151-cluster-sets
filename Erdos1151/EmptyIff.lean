/- Verification of Chojecki’s proof of Erdős #1151. Strong divergence is Liu's theorem.
Dependency: peilinliu66-dev/jsp956-erdos1151-formalization, bbc47020388df1615b4d5e57e08ff5a9f5b21524.
No license declared in that repository. Imported as a separate build dependency. -/
import Erdos1151.Necessity
import Liu.Erdos1151.StrongDivergenceTheorem

namespace Erdos1151

lemma liu_operator_eq (x : ℝ) (f : SpaceFun) (n : ℕ) :
    chebyshevOperator x n f = chebLagEval x f n := by
  rw [← interpolationPolynomial_eval]
  apply congrArg (Polynomial.eval x)
  let v (i : ℕ) := f ⟨_, xNode_mem_spaceI n i⟩
  have hd : (interpolationPolynomial n f).degree < (Finset.range n).card :=
    by simpa only [Finset.card_range] using interpolationPolynomial_degree n f
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      (interpolationPolynomial n f).eval (xNode n i) = v i :=
    interpolationPolynomial_node n f ⟨i, Finset.mem_range.mp hi⟩
  exact Lagrange.eq_interpolate_of_eval_eq (r := v) (nodes_injective n) hd he

theorem erdos_1151_empty_iff (x : SpaceI) : Realizes x ∅ ↔ OddRational x := by
  refine ⟨oddRational_of_empty, ?_⟩
  rintro ⟨p, q, hq, hx⟩
  obtain ⟨f, hf⟩ := rational_chebyshev_strong_divergence_all p q hq
  rw [← hx] at hf
  have he := finiteClusterSet_eq_empty_of_abs_tendsto_atTop hf
  rw [← finiteClusterSet_shift _ 1] at he
  exact ⟨f, by simpa only [finiteClusterSet, clusterSet, liu_operator_eq] using he⟩

#print axioms liu_operator_eq
#print axioms erdos_1151_empty_iff
end Erdos1151
