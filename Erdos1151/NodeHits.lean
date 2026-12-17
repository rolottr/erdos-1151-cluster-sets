import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1151

/-- At every reduced interior angle of even denominator, exact node rows occur
above every threshold. The integer identity fixes the indexing convention. -/
theorem even_denominator_node_hits {p q : ℕ} (hcop : p.Coprime q)
    (he : Even q) (hp : 0 < p) (hpq : p < q) (N : ℕ) :
    ∃ n > N, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (2 * k - 1) * q = 2 * n * p ∧
      Real.cos ((p : ℝ) * Real.pi / q) =
        Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / (2 * (n : ℝ))) := by
  obtain ⟨s, rfl⟩ := he
  have hs : 1 ≤ s := by omega
  have h2 : 2 ∣ s + s := ⟨s, by omega⟩
  have hop : Odd p := (hcop.of_dvd_right h2).odd_of_right
  let m := 2 * N + 1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨j, hj⟩ := hop.mul (show Odd m from ⟨N, rfl⟩)
  have hlt := Nat.mul_lt_mul_of_pos_right hpq hm
  have hn : N < s * m := by
    calc N < m := by dsimp [m]; omega
         _ ≤ s * m := by simpa using Nat.mul_le_mul_right m hs
  have hk : j + 1 ≤ s * m := by rw [Nat.add_mul, hj] at hlt; omega
  refine ⟨s * m, hn, j + 1, by omega, hk, ?_, ?_⟩
  · have h : 2 * (j + 1) - 1 = p * m := by omega
    rw [h]; ring
  · congr 1
    have hij : (p : ℝ) * m = 2 * j + 1 := by exact_mod_cast hj
    push_cast
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * (s : ℝ) * Real.pi) hij]

#print axioms even_denominator_node_hits
end Erdos1151
