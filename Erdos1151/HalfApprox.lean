import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos1151

/-- A nearest point on the grid of mesh 1 / N! competes with every fraction
of denominator at most N. Dirichlet supplies a strictly better fraction. -/
private theorem large_den {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ |α - r| < 1 / (r.den : ℝ) ^ 2 := by
  let F := N.factorial
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.factorial_pos N
  let b := round ((F : ℝ) * α)
  obtain ⟨r, hr, hbetter⟩ :=
    Real.exists_rat_abs_sub_lt_and_lt_of_irrational hα ((b : ℚ) / F)
  refine ⟨r, ?_, hr⟩
  by_contra! hsmall
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.pos hsmall
  have hc' : (F : ℝ) = r.den * (c : ℝ) := by exact_mod_cast hc
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hid : (F : ℝ) * (r : ℝ) = ((c : ℤ) * r.num : ℤ) := by
    rw [hc', Rat.cast_def]; push_cast; field_simp
  have hnear := round_le ((F : ℝ) * α) ((c : ℤ) * r.num)
  change |(F : ℝ) * α - b| ≤ _ at hnear
  push_cast at hbetter
  have hmul := mul_lt_mul_of_pos_left hbetter hF
  rw [← abs_of_pos hF, ← abs_mul, ← abs_mul] at hmul
  have hcancel : (F : ℝ) * ((b : ℝ) / F) = b := by field_simp
  rw [mul_sub, hid, mul_sub, abs_of_pos hF, hcancel] at hmul
  linarith

/-- For a reduced a / d, find d ≤ n < 2d whose numerator na lands at
floor(d / 2) modulo d. This also handles negative numerators. -/
private theorem hit_residue (r : ℚ) :
    ∃ n : ℕ, r.den ≤ n ∧ n < 2 * r.den ∧ ∃ z : ℤ,
      (n : ℤ) * r.num = (r.den : ℤ) / 2 + z * r.den := by
  let d : ℤ := r.den
  let h := d / 2
  obtain ⟨b, c, hbc⟩ := r.isCoprime_num_den
  let t := b * h
  let u := t % d
  have hd : 0 < d := by dsimp [d]; exact_mod_cast r.pos
  have hu : 0 ≤ u := Int.emod_nonneg _ hd.ne'
  have hu' : u < d := Int.emod_lt_of_pos _ hd
  have hdiv := Int.emod_add_mul_ediv t d
  change u + d * (t / d) = b * h at hdiv
  refine ⟨(u + d).toNat, ?_, ?_, -c * h + (1 - t / d) * r.num, ?_⟩
  · change r.den ≤ (u + (r.den : ℤ)).toNat
    omega
  · change (u + (r.den : ℤ)).toNat < 2 * r.den
    dsimp [d] at hu'
    omega
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ u + d)]
    change (u + d) * r.num = h + (-c * h + (1 - t / d) * r.num) * d
    change b * r.num + c * d = 1 at hbc
    linear_combination r.num * hdiv + h * hbc

/-- The distance to the nearest integer is witnessed by an explicit integer.
The row orders are positive and unbounded, with absolute constant five. -/
theorem irrational_half_approx {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ n > N, ∃ z : ℤ, |(n : ℝ) * α - 1 / 2 - z| ≤ 5 / (n : ℝ) := by
  obtain ⟨r, hdN, hr⟩ := large_den hα N
  obtain ⟨n, hdn, hnd, z, hz⟩ := hit_residue r
  refine ⟨n, lt_of_lt_of_le hdN hdn, z, ?_⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le r.pos hdn
  have h2 : (n : ℝ) < 2 * r.den := by exact_mod_cast hnd
  have hh : (r.den : ℤ) - 1 ≤ 2 * ((r.den : ℤ) / 2) ∧
      2 * ((r.den : ℤ) / 2) ≤ (r.den : ℤ) := by omega
  have hh₁ : (r.den : ℝ) - 1 ≤ 2 * (((r.den : ℤ) / 2 : ℤ) : ℝ) := by exact_mod_cast hh.1
  have hh₂ : 2 * (((r.den : ℤ) / 2 : ℤ) : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hh.2
  have hz' : (n : ℝ) * r.num = (((r.den : ℤ) / 2 : ℤ) : ℝ) + (z : ℝ) * r.den := by
    exact_mod_cast hz
  have hrr : (r : ℝ) * r.den = r.num := by rw [Rat.cast_def]; field_simp
  have hhabs : |(n : ℝ) * r - 1 / 2 - z| ≤ 1 / (2 * (r.den : ℝ)) := by
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < 2 * (r.den : ℝ) by positivity),
      ← abs_mul, abs_le]
    constructor <;> nlinarith [congrArg (fun x : ℝ => (n : ℝ) * x) hrr]
  have herror := mul_lt_mul_of_pos_left hr hn
  have htotal : |(n : ℝ) * α - 1 / 2 - z| ≤ (n : ℝ) * (1 / (r.den : ℝ) ^ 2) + 1 / (2 * (r.den : ℝ)) := by
    calc
      _ = |(n : ℝ) * (α - r) + ((n : ℝ) * r - 1 / 2 - z)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add (by simpa [abs_mul, abs_of_pos hn] using herror.le) hhabs)
  apply htotal.trans
  rw [le_div_iff₀ hn]
  field_simp
  nlinarith [mul_self_lt_mul_self hn.le h2, mul_lt_mul_of_pos_right h2 hd]

#print axioms irrational_half_approx
end Erdos1151
