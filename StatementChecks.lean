import Erdos1151

noncomputable section
namespace Erdos1151

section

#check (@even_denominator_node_hits : ∀ {p q : ℕ} (hcop : p.Coprime q)
    (he : Even q) (hp : 0 < p) (hpq : p < q) (N : ℕ), ∃ n > N, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (2 * k - 1) * q = 2 * n * p ∧
      Real.cos ((p : ℝ) * Real.pi / q) =
        Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / (2 * (n : ℝ))))
end

section
open Filter Real Topology

#check (@irrational_cluster : ∀ {x : SpaceI} (ha : Irrational (arccos x / π)) (f : SpaceFun), f x ∈ clusterSet (fun m => chebLagEval x f m.succ))
#check (@forced_cluster : ∀ {x : SpaceI} (hx : ¬ OddRational x) (f : SpaceFun), f x ∈ clusterSet (fun m => chebLagEval x f m.succ))
#check (@oddRational_of_empty : ∀ {x : SpaceI} (h : Realizes x ∅), OddRational x)
end

section
open Real

#check (@oddRational_iff_arccos_den : ∀ (x : SpaceI), OddRational x ↔ ∃ r : ℚ, arccos x / π = (r : ℝ) ∧ Odd r.den)
#check (@classification_reduced_denominator : ∀ (x : SpaceI) {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI), Realizes x A ↔ A.Nonempty ∨
      ∃ r : ℚ, arccos x / π = (r : ℝ) ∧ Odd r.den)
end

section
open Set Filter Topology

#check (@dense_nonexceptional_points : Dense {x : SpaceI | ¬ OddRational x})
#check (@no_common_two_point_target : ¬ ∃ f : SpaceFun, ∀ x : SpaceI,
      clusterSet (fun m => chebLagEval x f m.succ) = {(-1 : ℝ), 1})
#check (@domain_of_clusters_dense : ∀ (f : SpaceFun), Dense {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty})
#check (@closed_domain_of_clusters : ∀ (f : SpaceFun)
    (hc : IsClosed {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty}), {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty} = univ)
#check (@constant_domain_of_clusters : ∀ (c : ℝ), {x : SpaceI | (clusterSet (fun m =>
      chebLagEval x (ContinuousMap.const SpaceI c) m.succ)).Nonempty} = univ)
end

section
open Filter Topology

#check (@SpaceI : Set ℝ)
#check (@SpaceFun : Type)
example : SpaceFun = C(SpaceI, ℝ) := rfl
#check (@clusterSet : ∀ (u : ℕ → ℝ), Set ℝ)
#check (@thetaNode : ∀ (n k : ℕ), ℝ)
#check (@xNode : ∀ (n k : ℕ), ℝ)
#check (@xNode_mem_spaceI : ∀ (n k : ℕ), xNode n k ∈ SpaceI)
#check (@chebLagEval : ∀ (x0 : ℝ) (f : SpaceFun) (n : ℕ), ℝ)
#check (@OddRational : ∀ (x : ℝ), Prop)
#check (@Realizes : ∀ (x : ℝ) (A : Set ℝ), Prop)
#check (@erdos_1151_empty_iff_of_forced : ∀ {x : SpaceI}
    (positive : OddRational x → Realizes x ∅)
    (forced : ¬ OddRational x → ∀ f : SpaceFun,
      f x ∈ clusterSet (fun m => chebLagEval x f m.succ)), Realizes x ∅ ↔ OddRational x)
#check (@erdos_1151_classification_of_cases : ∀ {x : SpaceI} {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI)
    (nonempty : ∀ B : Set ℝ, IsClosed B → B ⊆ SpaceI → B.Nonempty → Realizes x B)
    (empty_iff : Realizes x ∅ ↔ OddRational x), Realizes x A ↔ A.Nonempty ∨ OddRational x)
#check (@nodes_injective : ∀ (n : ℕ), Set.InjOn (xNode n) (Finset.range n))
#check (@eval_at_node : ∀ (f : SpaceFun) {n k : ℕ} (hk : k < n), chebLagEval (xNode n k) f n = f ⟨_, xNode_mem_spaceI n k⟩)
end

section

#check (@liu_operator_eq : ∀ (x : ℝ) (f : SpaceFun) (n : ℕ), chebyshevOperator x n f = chebLagEval x f n)
#check (@erdos_1151_empty_iff : ∀ (x : SpaceI), Realizes x ∅ ↔ OddRational x)
end

section

#check (@irrational_half_approx : ∀ {α : ℝ} (hα : Irrational α) (N : ℕ), ∃ n > N, ∃ z : ℤ, |(n : ℝ) * α - 1 / 2 - z| ≤ 5 / (n : ℝ))
end

section
open Real Finset

#check (@lebesgue_bound : ∀ {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) {n : ℕ} (hn : 0 < n), ∑ i : Fin n, |coefficient n i (cos θ)| ≤ π + 4*|cos (n*θ)| *(1+log n))
#check (@eval_log_bound : ∀ {θ : ℝ} (ht : θ ∈ Set.Icc 0 π) {n : ℕ} (hn : 0 < n) (f : SpaceFun), |chebLagEval (cos θ) f n| ≤ (π + 4*|cos (n*θ)| *(1+log n))*‖f‖)
end

section
open Polynomial Polynomial.Chebyshev Finset Real

#check (@near_node_bound : ∀ {n k : ℕ} (hk : k < n) {θ D : ℝ}
    (hnear : |θ - thetaNode n k| * (n:ℝ)^2 ≤ D) (f : SpaceFun), |chebLagEval (cos θ) f n| ≤ (1+2*D)*‖f‖)
end

section
open Filter Topology

#check (@cluster_of_node_rows : ∀ {x : SpaceI}
    (rows : ∀ M : ℕ, ∃ m ≥ M, ∃ k < m.succ, xNode m.succ k = x) (f : SpaceFun), f x ∈ clusterSet (fun m => chebLagEval x f m.succ))
#check (@even_denominator_cluster : ∀ (a s : ℕ) (ha : Odd a) (hs : 0 < s) (hlt : a < 2*s)
    (f : SpaceFun), let x : SpaceI := ⟨Real.cos (a * Real.pi / (2*s)), Real.cos_mem_Icc _⟩
    f x ∈ clusterSet (fun m => chebLagEval x f m.succ))
#check (@eval_polynomial : ∀ {x : ℝ} (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree < n), chebLagEval x (p.toContinuousMapOn SpaceI) n = p.eval x)
#check (@eval_sub : ∀ (x : ℝ) (f g : SpaceFun) (n : ℕ), chebLagEval x (f-g) n = chebLagEval x f n - chebLagEval x g n)
#check (@converges_of_bounded : ∀ {x : SpaceI} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ j (g : SpaceFun), |chebLagEval x g (m j).succ| ≤ B * ‖g‖)
    (f : SpaceFun), Tendsto (fun j => chebLagEval x f (m j).succ) atTop (𝓝 (f x)))
end

section

#check (@erdos_1151_classification : ∀ (x : SpaceI) {A : Set ℝ}
    (hclosed : IsClosed A) (hsub : A ⊆ SpaceI), (∃ f : SpaceFun, clusterSet (fun m => chebLagEval x f m.succ) = A) ↔
      A.Nonempty ∨ ∃ p q : ℕ, Odd q ∧ (x:ℝ) = Real.cos (p * Real.pi / q))
end

section

#check (@empty_not_realized_at_zero : ¬ Realizes 0 ∅)
#check (@not_all_fixed_points_all_targets : ¬ ∀ (x : SpaceI) (A : Set ℝ), IsClosed A → A ⊆ SpaceI → Realizes x A)
#check (@arbitrary_fixed_point_nonempty : ∀ (x : SpaceI) {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI) (ha : A.Nonempty), Realizes x A)
#check (@historical_odd_point : ∀ (p q : ℕ) (_hp : Odd p) (hq : Odd q)
    {A : Set ℝ} (hc : IsClosed A) (hs : A ⊆ SpaceI), Realizes (Real.cos (p * Real.pi / q)) A)
#check (@endpoint_one_all_targets : ∀ {A : Set ℝ} (hc : IsClosed A) (hs : A ⊆ SpaceI), Realizes 1 A)
#check (@exists_point_all_targets : ∃ x : SpaceI, ∀ A : Set ℝ, IsClosed A → A ⊆ SpaceI → Realizes x A)
end

-- The Mathlib-only cardinal basis has the same definitions and theorem types
-- as the corresponding objects used in the full library.
#check (rfl : @CardinalBasis.angle = @angle)
#check (rfl : @CardinalBasis.node = @node)
#check (rfl : @CardinalBasis.coefficient = @coefficient)
#check (rfl : @CardinalBasis.angle_mem_Icc = @angle_mem_Icc)
#check (rfl : @CardinalBasis.angle_mul_degree = @angle_mul_degree)
#check (rfl : @CardinalBasis.coefficient_self = @coefficient_self)
#check (rfl : @CardinalBasis.abs_coefficient_formula = @abs_coefficient_formula)
end Erdos1151
