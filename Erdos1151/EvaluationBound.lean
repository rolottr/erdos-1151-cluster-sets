import Erdos1151.EmptyIff
import Erdos1151.Lebesgue
open Real Finset
namespace Erdos1151
/-- The same estimate for Hart's evaluation map on a continuous input. -/
theorem eval_log_bound {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) {n : ℕ} (hn : 0 < n) (f : SpaceFun) :
    |chebLagEval (cos θ) f n| ≤ (π + 4*|cos (n*θ)| *(1+log n))*‖f‖ := by
  rw [← liu_operator_eq, chebyshevOperator_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin n, |coefficient n i (cos θ)| * ‖f‖ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (lebesgue_bound ht hn) (norm_nonneg _)


#print axioms eval_log_bound
end Erdos1151
