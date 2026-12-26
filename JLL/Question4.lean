import JLL.WindowReduce

/-! The linear distance bound in terms of the cardinalities of the two families. -/

namespace JLL
open Window Finset
open scoped Classical

private lemma prob_card_iff {n : ℕ} {A : Set (P n)} [Fintype A] {r : ℝ} :
    r ≤ prob A ↔ r * n.factorial ≤ (A.toFinset.card : ℝ) := by
  have h : ∑ σ, oneA A σ = (A.toFinset.card : ℝ) := by
    calc
      _ = ∑ σ ∈ A.toFinset, (1 : ℝ) := by
        rw [← Fintype.sum_ite_mem A.toFinset]
        refine sum_congr rfl fun σ _ => ?_
        simp [oneA, Set.indicator]
      _ = _ := by simp
  rw [prob, mean, h, Fintype.card_perm, Fintype.card_fin, le_div_iff₀ (by positivity)]

/-- Question 4 in cardinality form, with the window rounded up to the next integer. -/
theorem question4_of (h : Window.PositiveWindow) (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (n : ℕ) (A B : Set (P n)),
      WindowClosed ⌈α * n⌉₊ A → WindowClosed ⌈α * n⌉₊ B →
      α * n.factorial ≤ (A.toFinset.card : ℝ) →
      α * n.factorial ≤ (B.toFinset.card : ℝ) →
      β * n.factorial ≤ ((A ∩ B).toFinset.card : ℝ) := by
  obtain ⟨β, hβ, bound⟩ := h α α hα hα
  refine ⟨β, hβ, fun n A B hA hB ha hb => ?_⟩
  rw [← prob_card_iff] at ha hb ⊢
  exact bound n _ (Nat.le_ceil _) A B hA hB ha hb

end JLL
