/-
Verification of Chojecki’s proof of Erdős #1151.
PR definitions from google-deepmind/formal-conjectures at be8f760bd6a866640dd11a9981d577d2e32f45f7.
Changed imports, metadata and enclosing section; new declarations below chebLagEval.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

noncomputable section

namespace Erdos1151

/-- Spatial interval `[-1, 1]`. -/
abbrev SpaceI : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Continuous real-valued functions on `[-1, 1]`. -/
abbrev SpaceFun := C(SpaceI, ℝ)

/-- The finite real cluster set of a real sequence. -/
def clusterSet (u : ℕ → ℝ) : Set ℝ :=
  {y | MapClusterPt y Filter.atTop u}

/-- The `k`-th Chebyshev-root angle in row `n`, zero-indexed. -/
def thetaNode (n k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))

/-- The corresponding Chebyshev root. -/
def xNode (n k : ℕ) : ℝ :=
  Real.cos (thetaNode n k)

lemma xNode_mem_spaceI (n k : ℕ) : xNode n k ∈ SpaceI :=
  Real.cos_mem_Icc _

/-- Chebyshev-root Lagrange interpolation evaluated at a fixed point. -/
def chebLagEval (x0 : ℝ) (f : SpaceFun) (n : ℕ) : ℝ :=
  Polynomial.eval x0
    (Lagrange.interpolate (Finset.range n) (fun k : ℕ => xNode n k)
      (fun k : ℕ => f ⟨xNode n k, xNode_mem_spaceI n k⟩))

open Filter Topology
def OddRational (x : ℝ) : Prop :=
  ∃ p q : ℕ, Odd q ∧ x = Real.cos (p * Real.pi / q)

def Realizes (x : ℝ) (A : Set ℝ) : Prop :=
  ∃ f : SpaceFun, clusterSet (fun m => chebLagEval x f m.succ) = A

theorem erdos_1151_empty_iff_of_forced {x : SpaceI}
    (positive : OddRational x → Realizes x ∅)
    (forced : ¬ OddRational x → ∀ f : SpaceFun,
      f x ∈ clusterSet (fun m => chebLagEval x f m.succ)) :
    Realizes x ∅ ↔ OddRational x := by
  refine ⟨?_, positive⟩
  rintro ⟨f, hf⟩
  by_contra h
  simpa [hf] using forced h f

theorem erdos_1151_classification_of_cases {x : SpaceI} {A : Set ℝ}
    (hc : IsClosed A) (hs : A ⊆ SpaceI)
    (nonempty : ∀ B : Set ℝ, IsClosed B → B ⊆ SpaceI → B.Nonempty → Realizes x B)
    (empty_iff : Realizes x ∅ ↔ OddRational x) :
    Realizes x A ↔ A.Nonempty ∨ OddRational x := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simpa using empty_iff
  · simp [nonempty A hc hs h, h]

lemma nodes_injective (n : ℕ) : Set.InjOn (xNode n) (Finset.range n) := by
  intro i hi j hj hij
  have hi' : i < n := Finset.mem_range.mp hi
  have hj' : j < n := Finset.mem_range.mp hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have interval (k : ℕ) (hk : k < n) : thetaNode n k ∈ Set.Icc 0 Real.pi := by
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    constructor
    · unfold thetaNode; positivity
    · unfold thetaNode
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (by linarith : 0 ≤ (2*(n:ℝ)-(2*k+1))) Real.pi_pos.le]
  have h := Real.strictAntiOn_cos.injOn (interval i hi') (interval j hj') hij
  unfold thetaNode at h
  have h' := (div_left_inj' (by positivity : 2 * (n : ℝ) ≠ 0)).mp h
  have h'' := (mul_left_inj' Real.pi_ne_zero).mp h'
  exact_mod_cast (by linarith : (i : ℝ) = j)

lemma eval_at_node (f : SpaceFun) {n k : ℕ} (hk : k < n) :
    chebLagEval (xNode n k) f n = f ⟨_, xNode_mem_spaceI n k⟩ :=
  Lagrange.eval_interpolate_at_node _ (nodes_injective n) (Finset.mem_range.mpr hk)

end Erdos1151
end
