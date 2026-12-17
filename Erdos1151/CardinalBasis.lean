import Erdos1151.Classification

open Polynomial Polynomial.Chebyshev Real Finset

noncomputable section
namespace Erdos1151.CardinalBasis

abbrev angle (n : ℕ) (i : Fin n) := thetaNode n i
abbrev node (n : ℕ) (i : Fin n) := xNode n i
def coefficient (n : ℕ) (i : Fin n) (x : ℝ) :=
  (Lagrange.basis univ (node n) i).eval x

private lemma inj (n : ℕ) : Function.Injective (node n) := by
  intro i j h
  exact Fin.ext (nodes_injective n (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) h)

theorem angle_mul_degree (n : ℕ) (i : Fin n) :
    (n : ℝ) * angle n i = (i.val : ℝ) * π + π / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  unfold angle thetaNode
  field_simp

theorem angle_mem_Icc (n : ℕ) (i : Fin n) : angle n i ∈ Set.Icc 0 π := by
  have h := angle_mul_degree n i
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  constructor
  · unfold angle thetaNode; positivity
  · apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [mul_le_mul_of_nonneg_right hi pi_pos.le, pi_pos]

theorem coefficient_self (n : ℕ) (i : Fin n) : coefficient n i (node n i) = 1 :=
  Lagrange.eval_basis_self (inj n).injOn (mem_univ i)

private lemma factorization (n : ℕ) :
    C (T ℝ n).leadingCoeff * Lagrange.nodal univ (node n) = T ℝ n := by
  have hr : (T ℝ n).roots = ((range n).image (xNode n)).val := roots_T_real n
  have hc : (T ℝ n).roots.card = (T ℝ n).natDegree := by
    rw [hr, ← Finset.card_def, card_image_of_injOn (nodes_injective n), card_range, natDegree_T]
    rfl
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  rw [hr] at hp
  convert hp using 2
  change _ = ∏ a ∈ (range n).image (xNode n), (X - C a)
  rw [prod_image (nodes_injective n), ← Fin.prod_univ_eq_prod_range]
  rfl

/-- Absolute cardinal weight off its own node, by factorization and differentiation of Tₙ. -/
theorem abs_coefficient_formula (n : ℕ) (i : Fin n) (θ : ℝ) (hne : cos θ ≠ node n i) :
    |coefficient n i (cos θ)| =
      |cos ((n : ℝ)*θ)| * sin (angle n i) / ((n : ℝ)*|cos θ - node n i|) := by
  let N := Lagrange.nodal univ (node n)
  let c := (T ℝ n).leadingCoeff
  have hfac : C c * N = T ℝ n := factorization n
  have hev := congrArg (eval (cos θ)) hfac
  simp only [eval_mul, eval_C, T_real_cos, Int.cast_natCast] at hev
  have hd := congrArg (fun P : ℝ[X] => (derivative P).eval (node n i)) hfac
  simp only [derivative_C_mul, eval_mul, eval_C, T_derivative_eq_U, Int.cast_natCast, eval_natCast] at hd
  have hs := U_real_cos (angle n i) ((n:ℤ)-1)
  push_cast at hs
  rw [sub_add_cancel, angle_mul_degree, sin_add] at hs
  simp only [cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one, cos_nat_mul_pi] at hs
  have hd' : c * (derivative N).eval (node n i) * sin (angle n i) = (n:ℝ)*(-1)^i.val := by
    rw [hd, mul_assoc]
    change (n:ℝ)*((U ℝ ((n:ℤ)-1)).eval (cos (angle n i)) * sin (angle n i)) = _
    rw [hs]
  have ha := congrArg abs hd'
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc n i).1 (angle_mem_Icc n i).2)] at ha
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  have hD : |(derivative N).eval (node n i)| ≠ 0 := by
    intro hz; rw [hz] at ha; linarith
  have hx : |cos θ-node n i| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [coefficient, Lagrange.eval_basis_not_at_node (mem_univ _) hne,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ _), ← hev]
  simp only [abs_mul, abs_inv]
  change |N.eval (cos θ)| * (|(derivative N).eval (node n i)|⁻¹ * _) = _
  field_simp
  linear_combination -|N.eval (cos θ)| * ha

end Erdos1151.CardinalBasis
