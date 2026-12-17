import Erdos1151.Main

open Set Filter Topology
namespace Erdos1151

/-- The nonexceptional evaluation points are dense in the whole closed interval. -/
theorem dense_nonexceptional_points : Dense {x : SpaceI | ¬ OddRational x} := by
  have hc : {x : ℝ | OddRational x}.Countable := by
    refine (countable_range (fun t : ℕ × ℕ => Real.cos (t.1 * Real.pi / t.2))).mono ?_
    rintro x ⟨p, q, _, rfl⟩
    exact ⟨(p, q), rfl⟩
  have hi := (hc.dense_compl ℝ).open_subset_closure_inter
    (isOpen_Ioo : IsOpen (Ioo (-1 : ℝ) 1))
  intro x
  apply closure_subtype.mpr
  have hinterval : (x : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact x.property
  apply (closure_mono (s := Ioo (-1 : ℝ) 1 ∩ {y : ℝ | OddRational y}ᶜ) ?_)
    (closure_minimal hi isClosed_closure hinterval)
  rintro y ⟨hy, hny⟩
  exact ⟨⟨y, hy.1.le, hy.2.le⟩, hny, rfl⟩

private theorem constant_cluster (x c : ℝ) :
    clusterSet (fun m => chebLagEval x (ContinuousMap.const SpaceI c) m.succ) = {c} := by
  have he (m : ℕ) : chebLagEval x (ContinuousMap.const SpaceI c) m.succ = c :=
    Erdos1151Formalization.chebLagEval_const_succ x c m
  ext y
  simp only [he, clusterSet, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨φ, _, hφ⟩ := h.tendsto_subseq
    exact tendsto_nhds_unique hφ tendsto_const_nhds
  · rintro rfl
    exact tendsto_const_nhds.mapClusterPt

/-- A single continuous function cannot have finite cluster set {-1,1} at every point. -/
theorem no_common_two_point_target :
    ¬ ∃ f : SpaceFun, ∀ x : SpaceI,
      clusterSet (fun m => chebLagEval x f m.succ) = {(-1 : ℝ), 1} := by
  rintro ⟨f, hf⟩
  let A : Set ℝ := {-1, 1}
  have hc : IsClosed A := (Set.Finite.insert (-1) (Set.finite_singleton 1)).isClosed
  have hsub : {x : SpaceI | ¬ OddRational x} ⊆ f ⁻¹' A := by
    intro x hx
    change f x ∈ ({-1, 1} : Set ℝ)
    simpa only [hf x] using forced_cluster hx f
  have hall (x : SpaceI) : f x ∈ A :=
    closure_minimal hsub (hc.preimage f.continuous) (dense_nonexceptional_points x)
  have hcst : (∀ x, f x = -1) ∨ (∀ x, f x = 1) := by
    by_contra! h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb⟩ := h.2
    have hfa : f a = 1 := (hall a).resolve_left ha
    have hfb : f b = -1 := (hall b).resolve_right hb
    have : PreconnectedSpace SpaceI := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    obtain ⟨z, hz⟩ := intermediate_value_univ b a f.continuous
      (show (0 : ℝ) ∈ Icc (f b) (f a) by rw [hfb, hfa]; constructor <;> norm_num)
    have := hall z
    simp [A, hz] at this
  let x : SpaceI := ⟨0, by constructor <;> norm_num⟩
  have impossible (c : ℝ) (h : ∀ t, f t = c) : False := by
    have he : f = ContinuousMap.const SpaceI c := ContinuousMap.ext h
    have eq := hf x
    rw [he, constant_cluster] at eq
    have hm : (-1 : ℝ) ∈ ({c} : Set ℝ) := eq ▸ by simp
    have hp : (1 : ℝ) ∈ ({c} : Set ℝ) := eq ▸ by simp
    simp only [mem_singleton_iff] at hm hp
    linarith
  exact hcst.elim (impossible _) (impossible _)

/-- For every function, points admitting a finite cluster value contain a dense subset. -/
theorem domain_of_clusters_dense (f : SpaceFun) :
    Dense {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty} :=
  dense_nonexceptional_points.mono fun x hx => ⟨f x, forced_cluster hx f⟩

/-- If the set of points admitting a finite cluster value is closed, it is the entire interval. -/
theorem closed_domain_of_clusters (f : SpaceFun)
    (hc : IsClosed {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty}) :
    {x : SpaceI | (clusterSet (fun m => chebLagEval x f m.succ)).Nonempty} = univ := by
  simpa only [hc.closure_eq] using (domain_of_clusters_dense f).closure_eq

/-- Every constant function attains the whole interval as its domain of finite clustering. -/
theorem constant_domain_of_clusters (c : ℝ) :
    {x : SpaceI | (clusterSet (fun m =>
      chebLagEval x (ContinuousMap.const SpaceI c) m.succ)).Nonempty} = univ := by
  simp [constant_cluster]

#print axioms dense_nonexceptional_points
#print axioms no_common_two_point_target
#print axioms domain_of_clusters_dense
#print axioms closed_domain_of_clusters
#print axioms constant_domain_of_clusters
end Erdos1151
