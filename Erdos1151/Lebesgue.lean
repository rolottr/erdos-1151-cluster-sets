import Erdos1151.CardinalBasis
open Real Finset
noncomputable section
namespace Erdos1151
open CardinalBasis

private lemma chord_bound {t u : ℝ} (ht : t ∈ Set.Icc 0 π) (hu : u ∈ Set.Icc 0 π) :
    sin u * |t-u| ≤ π * |cos t - cos u| := by
  have hm := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1,hu.1] : 0 ≤ (t+u)/2)
    (by linarith [ht.2,hu.2])
  have hd : |(t-u)/2| ≤ π/2 := abs_le.mpr ⟨by linarith [hu.2,ht.1], by linarith [ht.2,hu.1]⟩
  have hs := mul_le_sin (abs_nonneg _) hd
  rw [← abs_sin_eq_sin_abs_of_abs_le_pi (hd.trans (by linarith [pi_pos]))] at hs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hgap : |t-u| ≤ π * |sin ((t-u)/2)| := by
    have H := mul_le_mul_of_nonneg_left hs pi_pos.le
    field_simp at H
    linarith
  have hu' : sin u ≤ 2*sin ((t+u)/2) := by
    have he := sin_add_sin t u
    nlinarith [sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2,
      mul_nonneg hm (sub_nonneg.mpr (cos_le_one ((t-u)/2)))]
  rw [cos_sub_cos, abs_mul, abs_mul, abs_of_nonneg hm]
  norm_num
  nlinarith [mul_le_mul hu' hgap (abs_nonneg (t-u)) (by linarith)]

private lemma weighted_gap (n : ℕ) (i : Fin n) {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) :
    |coefficient n i (cos θ)| * ((n:ℝ) * |θ-angle n i|) ≤ π * |cos (n*θ)| := by
  by_cases hn : cos θ = node n i
  · have he := strictAntiOn_cos.injOn ht (angle_mem_Icc n i) hn
    simp [he]; positivity
  have hi : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hc : 0 < |cos θ-node n i| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hb := chord_bound ht (angle_mem_Icc n i)
  change _ ≤ π * |cos θ - node n i| at hb
  rw [abs_coefficient_formula _ _ _ hn, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hi hc)]
  nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg (cos (n*θ))) hi.le)]

private lemma weight_le_pi (n : ℕ) (i : Fin n) {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) :
    |coefficient n i (cos θ)| ≤ π := by
  by_cases he : θ = angle n i
  · subst θ
    change |coefficient n i (node n i)| ≤ π
    simpa [coefficient_self] using pi_gt_three.le.trans' (by norm_num : (1:ℝ) ≤ 3)
  have hcos : cos ((n:ℝ)*angle n i) = 0 := by
    rw [angle_mul_degree, cos_add]; simp
  have hd := abs_cos_sub_cos_le ((n:ℝ)*θ) ((n:ℝ)*angle n i)
  rw [hcos, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hd
  have hi : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply (mul_le_mul_iff_left₀ (mul_pos hi (abs_pos.mpr (sub_ne_zero.mpr he)))).mp
  exact (weighted_gap n i ht).trans (mul_le_mul_of_nonneg_left hd pi_pos.le)

private def distanceIndex {n : ℕ} (i k : Fin n) := if i < k then k.val-i.val else i.val-k.val

private lemma scaled_spacing {n : ℕ} (i k : Fin n) :
    (n:ℝ)*|angle n i-angle n k| = distanceIndex i k * π := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [← abs_of_pos hn, ← abs_mul]
  have he : (n:ℝ)*(angle n i-angle n k) = ((i.val:ℝ)-k.val)*π := by
    unfold CardinalBasis.angle thetaNode; field_simp; ring
  rw [he, abs_mul, abs_of_pos pi_pos]
  congr 1
  unfold distanceIndex
  split_ifs with h
  · rw [abs_of_nonpos (by apply sub_nonpos.mpr; exact_mod_cast h.le : (i.val:ℝ) - k.val ≤ 0), Nat.cast_sub h.le]
    ring
  · rw [abs_of_nonneg (by apply sub_nonneg.mpr; exact_mod_cast (le_of_not_gt h) : 0 ≤ (i.val:ℝ)-k.val),
      Nat.cast_sub (le_of_not_gt h)]

private lemma off_weight {n : ℕ} (k i : Fin n) (hne : i ≠ k)
    {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) (hk : (n:ℝ)*|θ-angle n k| ≤ π/2) :
    |coefficient n i (cos θ)| ≤ 2*|cos (n*θ)| / distanceIndex i k := by
  have hi : 0 < distanceIndex i k := by
    have : i.val ≠ k.val := fun h => hne (Fin.ext h)
    unfold distanceIndex
    split_ifs <;> omega
  have H := mul_le_mul_of_nonneg_left (abs_sub_le (angle n i) θ (angle n k)) (Nat.cast_nonneg n)
  rw [scaled_spacing, abs_sub_comm (angle n i), mul_add] at H
  have h1 : (1:ℝ) ≤ distanceIndex i k := by exact_mod_cast hi
  have hgap : (distanceIndex i k:ℝ)*π ≤ 2*((n:ℝ)*|θ-angle n i|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) pi_pos.le]
  apply (le_div_iff₀ (by exact_mod_cast hi)).mpr
  apply (mul_le_mul_iff_left₀ pi_pos).mp
  nlinarith [mul_le_mul_of_nonneg_left hgap (abs_nonneg (coefficient n i (cos θ))),
    weighted_gap n i ht]

private lemma nearest {n : ℕ} (hn : 0 < n) {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) :
    ∃ k : Fin n, (n:ℝ)*|θ-angle n k| ≤ π/2 := by
  let y := (n:ℝ)*θ/π
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (Nat.cast_nonneg n) ht.1) pi_pos.le
  have hy' : y ≤ n := (div_le_iff₀ pi_pos).mpr (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n))
  let k := min ⌊y⌋₊ (n-1)
  have hk : k < n := lt_of_le_of_lt (min_le_right ..) (by omega)
  have hl : (k:ℝ) ≤ y := le_trans (by exact_mod_cast min_le_left ⌊y⌋₊ (n-1)) (Nat.floor_le hy)
  have hu : y ≤ (k:ℝ)+1 := by
    by_cases h : ⌊y⌋₊ ≤ n-1
    · simpa [k,min_eq_left h] using (Nat.lt_floor_add_one y).le
    · simpa [k,min_eq_right (by omega : n-1 ≤ ⌊y⌋₊),Nat.cast_sub (by omega : 1 ≤ n)] using hy'
  let j : Fin n := ⟨k,hk⟩
  refine ⟨j, ?_⟩
  have he : (n:ℝ)*θ = y*π := (div_mul_cancel₀ _ pi_ne_zero).symm
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, mul_sub, he,
    angle_mul_degree, abs_le]
  change _ ≤ y*π - ((k:ℝ)*π + π/2) ∧ _ ≤ _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hl) pi_pos.le,
    mul_nonneg (sub_nonneg.mpr hu) pi_pos.le]

/-- The pointwise Lebesgue function, with its largest possible near-node
contribution separated from both harmonic tails. -/
theorem lebesgue_bound {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, |coefficient n i (cos θ)| ≤ π + 4*|cos (n*θ)| *(1+log n) := by
  classical
  obtain ⟨k,hk⟩ := nearest hn ht
  let C := 2*|cos ((n:ℝ)*θ)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let s := (univ : Finset (Fin n)).erase k
  let e (i : Fin n) : ℕ × Bool := (distanceIndex i k, decide (i < k))
  let t := (Icc 1 n) ×ˢ (univ : Finset Bool)
  have hj : Set.InjOn e s := by
    intro i _ j _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change distanceIndex i k = distanceIndex j k at h₁
    change decide (i < k) = decide (j < k) at h₂
    have heq : i < k ↔ j < k := by simpa using h₂
    apply Fin.ext
    unfold distanceIndex at h₁
    split_ifs at h₁ <;> omega
  have hsub : image e s ⊆ t := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hi' : i ≠ k := (mem_erase.mp hi).1
    have hne : i.val ≠ k.val := fun h => hi' (Fin.ext h)
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ?_, mem_univ _⟩
    change 1 ≤ distanceIndex i k ∧ distanceIndex i k ≤ n
    unfold distanceIndex
    split_ifs <;> omega
  have H := sum_le_sum_of_injOn (f := fun i => |coefficient n i (cos θ)|)
    (g := fun a : ℕ × Bool => C / a.1) e hj hsub
    (fun i hi => off_weight k i (mem_erase.mp hi).1 ht hk)
    (fun a _ _ => div_nonneg hC (Nat.cast_nonneg _))
  have hsum : ∑ a ∈ t, C / (a.1:ℝ) = 2*C*(harmonic n:ℝ) := by
    simp [t, sum_product, harmonic_eq_sum_Icc, div_eq_mul_inv, mul_sum, two_mul, add_mul]
  rw [hsum] at H
  rw [← add_sum_erase _ _ (mem_univ k)]
  apply add_le_add (weight_le_pi n k ht)
  change ∑ i ∈ s, _ ≤ _
  apply H.trans
  calc
    _ ≤ 2*C*(1+log n) := by gcongr; exact harmonic_le_one_add_log n
    _ = _ := by dsimp [C]; ring

end Erdos1151
