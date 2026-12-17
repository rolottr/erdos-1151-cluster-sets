/- Verification of Chojecki’s proof of Erdős #1151. -/
import Erdos1151.Forced
import Erdos1151.NearNode
import Erdos1151.HalfApprox

open Filter Real Topology
noncomputable section
namespace Erdos1151

private lemma irrational_near_rows {α : ℝ} (ha : Irrational α) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (M : ℕ) : ∃ m ≥ M, ∃ k < m.succ,
      |α*π - thetaNode m.succ k| * (m.succ:ℝ)^2 ≤ 5*π := by
  obtain ⟨n, hn, z, hz⟩ := irrational_half_approx ha (M+10)
  have hn' : 10 < (n : ℝ) := by exact_mod_cast (by omega : 10 < n)
  have hsmall : 5/(n:ℝ) < 1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have h := abs_lt.mp (hz.trans_lt hsmall)
  have hz0 : 0 ≤ z := by
    by_contra! hneg
    have H : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) h0]
  have hzn : z < n := by
    by_contra! H
    have hle : (n:ℝ) ≤ z := by exact_mod_cast H
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (sub_nonneg.mpr h1)]
  refine ⟨n-1, by omega, z.toNat, by omega, ?_⟩
  rw [show (n-1).succ = n by omega]
  have hn0 : 0 < (n:ℝ) := by linarith
  have hc : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
  have he : α*π - thetaNode n z.toNat = ((n:ℝ)*α-1/2-z)*π/n := by
    unfold thetaNode; rw [hc]; field_simp; ring
  rw [he, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hn0]
  calc
    _ = (|(n:ℝ)*α-1/2-z| *(n:ℝ))*π := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn0).mp hz) pi_pos.le

theorem irrational_cluster {x : SpaceI} (ha : Irrational (arccos x / π)) (f : SpaceFun) :
    f x ∈ clusterSet (fun m => chebLagEval x f m.succ) := by
  let α := arccos x / π
  have h0 : 0 ≤ α := div_nonneg (arccos_nonneg _) pi_pos.le
  have h1 : α ≤ 1 := (div_le_iff₀ pi_pos).mpr (by simpa using arccos_le_pi (x:ℝ))
  choose m hm k hk hd using irrational_near_rows ha h0 h1
  have htop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hcos : cos ((arccos x / π) * π) = x := by
    rw [div_mul_cancel₀ _ pi_ne_zero, cos_arccos x.property.1 x.property.2]
  apply MapClusterPt.of_comp htop
  apply Filter.Tendsto.mapClusterPt
  apply converges_of_bounded htop (B := 1+2*(5*π)) (by positivity)
  intro j g
  simpa only [hcos] using near_node_bound (hk j) (hd j) g

/-- Necessity in Chojecki's Theorem 1.1(b), with the forced value identified. -/
theorem forced_cluster {x : SpaceI} (hx : ¬ OddRational x) (f : SpaceFun) :
    f x ∈ clusterSet (fun m => chebLagEval x f m.succ) := by
  by_cases hir : Irrational (arccos x / π)
  · exact irrational_cluster hir f
  obtain ⟨r, hr⟩ := Classical.not_not.mp hir
  have hnon : 0 ≤ (r:ℝ) := hr ▸ div_nonneg (arccos_nonneg _) pi_pos.le
  have hnum := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hnon)
  let a := r.num.natAbs
  have hcast : (a:ℝ) = r.num := by
    simpa [a] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hθ : arccos x = a*π/r.den := by
    rw [Rat.cast_def, ← hcast] at hr
    field_simp at hr ⊢
    linarith
  have hxcos : (x:ℝ) = cos (a*π/r.den) := by
    rw [← hθ, cos_arccos x.property.1 x.property.2]
  have hop : ¬ Odd r.den := fun h => hx ⟨a, r.den, h, hxcos⟩
  obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hop
  have hs' : r.den = 2*s := by omega
  have hden := r.pos
  have hspos : 0 < s := by omega
  have hao : Odd a := (r.reduced.of_dvd_right (show 2 ∣ r.den from ⟨s, hs'⟩)).odd_of_right
  have hle : a ≤ r.den := by
    have H := arccos_le_pi (x:ℝ)
    rw [hθ, div_le_iff₀ hd] at H
    rw [mul_comm π] at H
    exact_mod_cast (le_of_mul_le_mul_right H pi_pos)
  have hlt : a < 2*s := by obtain ⟨u,hu⟩ := hao; omega
  have hxeq : cos (a*π/(2*(s:ℝ))) = x := by
    rw [hxcos, hs']; push_cast; rfl
  have hsx : (⟨_, cos_mem_Icc _⟩ : SpaceI) = x := Subtype.ext hxeq
  simpa only [hsx, hxeq] using even_denominator_cluster a s hao hspos hlt f

theorem oddRational_of_empty {x : SpaceI} (h : Realizes x ∅) : OddRational x := by
  by_contra hn
  obtain ⟨f, hf⟩ := h
  simpa [hf] using forced_cluster hn f

end Erdos1151
