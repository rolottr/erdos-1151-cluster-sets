import Erdos1151.Main

namespace Erdos1151

/-- At the specific evaluation point zero, the empty finite cluster set is impossible. -/
theorem empty_not_realized_at_zero : ¬ Realizes 0 ∅ := by
  rintro ⟨f, hf⟩
  have h := even_denominator_cluster 1 1 (by decide) (by decide) (by decide) f
  simp [Real.cos_pi_div_two, hf] at h

/-- Allowing the empty set makes the assertion for all fixed evaluation points false. -/
theorem not_all_fixed_points_all_targets :
    ¬ ∀ (x : SpaceI) (A : Set ℝ), IsClosed A → A ⊆ SpaceI → Realizes x A := by
  intro h
  exact empty_not_realized_at_zero (h ⟨0, by constructor <;> norm_num⟩ ∅
    isClosed_empty (Set.empty_subset _))

/-- Each fixed point admits every nonempty closed target contained in the interval. -/
theorem arbitrary_fixed_point_nonempty (x : SpaceI) {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI) (ha : A.Nonempty) : Realizes x A :=
  (erdos_1151_classification x hc hs).2 (Or.inl ha)

/-- At each historical odd-numerator, odd-denominator point, every closed target is attained. -/
theorem historical_odd_point (p q : ℕ) (_hp : Odd p) (hq : Odd q)
    {A : Set ℝ} (hc : IsClosed A) (hs : A ⊆ SpaceI) :
    Realizes (Real.cos (p * Real.pi / q)) A :=
  (erdos_1151_classification ⟨_, Real.cos_mem_Icc _⟩ hc hs).2 (Or.inr ⟨p, q, hq, rfl⟩)

/-- When the evaluation point can be chosen, the single point one works for all closed targets. -/
theorem endpoint_one_all_targets {A : Set ℝ} (hc : IsClosed A) (hs : A ⊆ SpaceI) :
    Realizes 1 A :=
  (erdos_1151_classification ⟨1, by constructor <;> norm_num⟩ hc hs).2
    (Or.inr ⟨0, 1, by decide, by simp⟩)

/-- A common evaluation point can be chosen before the target, with a separate witness for each target. -/
theorem exists_point_all_targets :
    ∃ x : SpaceI, ∀ A : Set ℝ, IsClosed A → A ⊆ SpaceI → Realizes x A :=
  ⟨⟨1, by constructor <;> norm_num⟩, fun _ hc hs => endpoint_one_all_targets hc hs⟩

#print axioms exists_point_all_targets
#print axioms empty_not_realized_at_zero
#print axioms not_all_fixed_points_all_targets
#print axioms arbitrary_fixed_point_nonempty
#print axioms historical_odd_point
#print axioms endpoint_one_all_targets
end Erdos1151
