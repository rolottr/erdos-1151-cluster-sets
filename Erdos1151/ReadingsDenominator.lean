import Erdos1151.Main

open Real
namespace Erdos1151

/-- On the spatial interval, an odd-denominator cosine representation is equivalent
to the normalized angle arccos(x)/π being rational with odd reduced denominator. -/
theorem oddRational_iff_arccos_den (x : SpaceI) :
    OddRational x ↔ ∃ r : ℚ, arccos x / π = (r : ℝ) ∧ Odd r.den := by
  constructor
  · rintro ⟨p, q, hq, hx⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have he : cos (p * π / q) = cos (arccos x) := by
      rw [cos_arccos x.property.1 x.property.2, ← hx]
    obtain ⟨k, hk⟩ := cos_eq_cos_iff.mp he
    have rational_witness (a : ℤ)
        (ha : arccos x / π = (a : ℝ) / q) :
        ∃ r : ℚ, arccos x / π = (r : ℝ) ∧ Odd r.den := by
      refine ⟨Rat.divInt a q, ?_, hq.of_dvd_nat ?_⟩
      · simpa only [Rat.cast_divInt, Int.cast_natCast] using ha
      · exact_mod_cast Rat.den_dvd a (q : ℤ)
    rcases hk with h | h
    · apply rational_witness (2 * k * q + p)
      rw [h]; push_cast; field_simp
    · apply rational_witness (2 * k * q - p)
      rw [h]; push_cast; field_simp
  · rintro ⟨r, hr, hodd⟩
    have hrpos : 0 ≤ (r : ℝ) := hr ▸ div_nonneg (arccos_nonneg _) pi_pos.le
    have hnum := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hrpos)
    have hcast : (r.num.natAbs : ℝ) = r.num := by
      simpa using congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hangle : arccos x = r.num.natAbs * π / r.den := by
      rw [Rat.cast_def, ← hcast] at hr
      field_simp at hr ⊢
      linarith
    exact ⟨r.num.natAbs, r.den, hodd, by rw [← hangle, cos_arccos x.property.1 x.property.2]⟩

/-- The fixed-point classification written directly in terms of the reduced denominator
of the unique normalized angle. -/
theorem classification_reduced_denominator (x : SpaceI) {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI) :
    Realizes x A ↔ A.Nonempty ∨
      ∃ r : ℚ, arccos x / π = (r : ℝ) ∧ Odd r.den := by
  rw [← oddRational_iff_arccos_den]
  exact erdos_1151_classification x hc hs

#print axioms oddRational_iff_arccos_den
#print axioms classification_reduced_denominator
end Erdos1151
