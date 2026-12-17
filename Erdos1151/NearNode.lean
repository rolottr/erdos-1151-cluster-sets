/- Verification of Chojecki’s proof of Erdős #1151.
The near-node bound here uses Chebyshev quadrature from Mathlib. -/
import Erdos1151.Classification

open Polynomial Polynomial.Chebyshev Finset Real
noncomputable section
namespace Erdos1151

private lemma quadrature_pair {n i j : ℕ} (hi : i < n) (hj : j < n) :
    sumZeroes n (T ℝ i * T ℝ j) =
      if i = j then (if j = 0 then π else π / 2) else 0 := by
  rw [← integral_eq_sumZeroes (by omega : n ≠ 0)]
  · simp_rw [eval_mul]
    split_ifs with h h0
    · subst i; subst j; exact integral_eval_T_real_mul_self_measureT_zero
    · subst i; exact integral_T_real_mul_self_measureT_of_ne_zero h0
    · exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne h
  · rw [degree_mul, degree_T, degree_T]
    norm_cast
    omega

private lemma expand_poly {n : ℕ} {P : ℝ[X]} (hd : P.degree < n) :
    ∃ c : ℕ → ℝ, P = ∑ i ∈ range n, c i • T ℝ i := by
  have hm : P ∈ degreeLT ℝ n := mem_degreeLT.mpr hd
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
      show Set.Iio n = range n by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc.symm⟩

private lemma coefficient_bound {n j : ℕ} (hj : j < n) {P : ℝ[X]} {c : ℕ → ℝ}
    (hexp : P = ∑ i ∈ range n, c i • T ℝ i) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ i < n, |P.eval (xNode n i)| ≤ M) :
    |c j| ≤ 2*M := by
  have hproj : sumZeroes n (P * T ℝ j) = c j * (if j = 0 then π else π/2) := by
    rw [hexp, sum_mul]
    simp_rw [smul_mul_assoc, sumZeroes_sum, sumZeroes_smul]
    rw [sum_eq_single j]
    · simp [quadrature_pair hj hj]
    · intro i hi hij
      simp [quadrature_pair (mem_range.mp hi) hj, hij]
    · simp [hj]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he (i : ℕ) : cos ((2*(i:ℝ)+1)/(2*n)*π) = xNode n i := by
    unfold xNode thetaNode
    congr 1; ring
  have hsum : |sumZeroes n (P * T ℝ j)| ≤ π*M := by
    unfold sumZeroes
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π/(n:ℝ))]
    calc
      _ ≤ (π/n) * ∑ _i ∈ range n, M := by
        gcongr
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i hi
        rw [eval_mul, abs_mul, he]
        simpa using mul_le_mul (bound i (mem_range.mp hi))
          (abs_eval_T_real_le_one (j:ℤ) (abs_le.mpr (xNode_mem_spaceI n i)))
          (abs_nonneg _) hM
      _ = _ := by simp; field_simp
  rw [hproj, abs_mul] at hsum
  split_ifs at hsum with h
  · rw [abs_of_pos pi_pos] at hsum
    by_contra! hh
    nlinarith [mul_pos pi_pos (sub_pos.mpr hh), mul_nonneg hM pi_pos.le]
  · rw [abs_of_pos (show 0 < π / 2 by positivity)] at hsum
    by_contra! hh
    nlinarith [mul_pos pi_pos (sub_pos.mpr hh)]

/-- For an angle within D/n² of one node, the interpolation functional is
bounded by 1+2D. The bound is uniform over the chosen rows. -/
theorem near_node_bound {n k : ℕ} (hk : k < n) {θ D : ℝ}
    (hnear : |θ - thetaNode n k| * (n:ℝ)^2 ≤ D) (f : SpaceFun) :
    |chebLagEval (cos θ) f n| ≤ (1+2*D)*‖f‖ := by
  let P := Lagrange.interpolate (range n) (xNode n)
    (fun i => f ⟨_, xNode_mem_spaceI n i⟩)
  have he (i : ℕ) (hi : i < n) :
      P.eval (xNode n i) = f ⟨_, xNode_mem_spaceI n i⟩ :=
    Lagrange.eval_interpolate_at_node _ (nodes_injective n) (mem_range.mpr hi)
  have hb (i : ℕ) (hi : i < n) : |P.eval (xNode n i)| ≤ ‖f‖ := by
    rw [he i hi]; exact f.norm_coe_le_norm _
  have hd : P.degree < n := by
    simpa [P] using Lagrange.degree_interpolate_lt (fun i => f ⟨_, xNode_mem_spaceI n i⟩)
      (nodes_injective n)
  obtain ⟨c, hc⟩ := expand_poly hd
  have hc' (i : ℕ) (hi : i < n) := coefficient_bound hi hc (norm_nonneg f) hb
  have hev (φ : ℝ) : P.eval (cos φ) = ∑ i ∈ range n, c i * cos (i*φ) := by
    rw [hc, eval_finsetSum]
    simp [eval_smul, T_real_cos]
  have hdiff : |P.eval (cos θ) - P.eval (xNode n k)| ≤ 2*‖f‖ * D := by
    rw [xNode, hev, hev, ← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ range n, (2*‖f‖) * ((n:ℝ) * |θ - thetaNode n k|) := by
        apply sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul (hc' i (mem_range.mp hi)) _ (abs_nonneg _) (by positivity)
        apply (abs_cos_sub_cos_le _ _).trans
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
        gcongr; exact_mod_cast (mem_range.mp hi).le
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        convert mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2*‖f‖ by positivity) using 1; ring
  change |P.eval (cos θ)| ≤ _
  calc
    _ ≤ |P.eval (cos θ) - P.eval (xNode n k)| + |P.eval (xNode n k)| := by simpa using abs_sub_le (P.eval (cos θ)) (P.eval (xNode n k)) 0
    _ ≤ _ := by nlinarith [hb k hk]

end Erdos1151
