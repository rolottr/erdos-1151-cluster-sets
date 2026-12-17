/- Verification of Chojecki’s proof of Erdős #1151. New Lean proofs over Mathlib. -/
import Erdos1151.Classification

open Filter Topology
noncomputable section
namespace Erdos1151

lemma cluster_of_node_rows {x : SpaceI}
    (rows : ∀ M : ℕ, ∃ m ≥ M, ∃ k < m.succ, xNode m.succ k = x) (f : SpaceFun) :
    f x ∈ clusterSet (fun m => chebLagEval x f m.succ) := by
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  apply frequently_atTop.mpr
  intro M
  obtain ⟨m, hm, k, hk, hx⟩ := rows M
  refine ⟨m, hm, ?_⟩
  rw [← hx, eval_at_node f hk]
  have e : (⟨_, xNode_mem_spaceI _ _⟩ : SpaceI) = x := Subtype.ext hx
  rw [e]; exact mem_of_mem_nhds hU

theorem even_denominator_cluster (a s : ℕ) (ha : Odd a) (hs : 0 < s) (hlt : a < 2*s)
    (f : SpaceFun) :
    let x : SpaceI := ⟨Real.cos (a * Real.pi / (2*s)), Real.cos_mem_Icc _⟩
    f x ∈ clusterSet (fun m => chebLagEval x f m.succ) := by
  dsimp only
  apply cluster_of_node_rows
  intro M
  obtain ⟨u, hu⟩ := ha
  let t := 2*M+1
  let n := s*t
  have ht : 0 < t := by dsimp [t]; omega
  have hn : 0 < n := Nat.mul_pos hs ht
  have hM : M < n := lt_of_lt_of_le (by dsimp [t]; omega : M < t)
    (by simpa [n] using Nat.mul_le_mul_right t hs)
  let k := u*t+M
  have hk : 2*k+1 = a*t := by dsimp [k,t]; rw [hu]; ring
  have hkn : k < n := by
    have := Nat.mul_lt_mul_of_pos_right hlt ht
    dsimp [n]; rw [← hk, Nat.mul_assoc] at this; omega
  refine ⟨n-1, by omega, k, by omega, ?_⟩
  rw [show (n-1).succ = n by omega]
  apply congrArg Real.cos
  unfold thetaNode
  have hk' : 2*(k:ℝ)+1 = (a:ℝ)*t := by exact_mod_cast hk
  rw [hk']
  dsimp [n]; push_cast
  field_simp

lemma eval_polynomial {x : ℝ} (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree < n) :
    chebLagEval x (p.toContinuousMapOn SpaceI) n = p.eval x := by
  have hd : p.degree < (Finset.range n).card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by simpa using hn)
  exact congrArg (Polynomial.eval x) (Lagrange.eq_interpolate (f := p) (nodes_injective n) hd).symm

lemma eval_sub (x : ℝ) (f g : SpaceFun) (n : ℕ) :
    chebLagEval x (f-g) n = chebLagEval x f n - chebLagEval x g n := by
  unfold chebLagEval
  rw [← Polynomial.eval_sub, ← map_sub]
  rfl

theorem converges_of_bounded {x : SpaceI} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ j (g : SpaceFun), |chebLagEval x g (m j).succ| ≤ B * ‖g‖)
    (f : SpaceFun) :
    Tendsto (fun j => chebLagEval x f (m j).succ) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 f (ε/(B+1)) (by positivity)
  let g := p.toContinuousMapOn SpaceI
  have hsmall : (B+1) * ‖f-g‖ < ε := by
    rw [norm_sub_rev, mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hp
  filter_upwards [hm.eventually_ge_atTop p.natDegree] with j hj
  have he := eval_polynomial (x := (x : ℝ)) p (Nat.lt_succ_of_le hj)
  have he' : chebLagEval x g (m j).succ = g x := he
  rw [Real.dist_eq]
  calc
    _ ≤ |chebLagEval x f (m j).succ - chebLagEval x g (m j).succ| + |g x - f x| := by
      rw [he']; exact abs_sub_le _ _ _
    _ ≤ B * ‖f-g‖ + ‖f-g‖ := by
      rw [← eval_sub, abs_sub_comm (g x)]
      exact add_le_add (bound _ _) ((f-g).norm_coe_le_norm x)
    _ < ε := by linarith

end Erdos1151
