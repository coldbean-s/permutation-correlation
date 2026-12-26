import JLL.Allowed
import JLL.Bridge
import JLL.Window
import JLL.Question4

namespace JLL
open Window
open scoped Classical

theorem word_estimate : Window.WordEstimate := Window.word_bound buffered

theorem positive_window : Window.PositiveWindow :=
  reduce_window (fun _ _ hd hle _ _ hf hg => allowed_assoc_sum hd hle hf hg) word_estimate

theorem question4 (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (n : ℕ) (A B : Set (P n)),
      WindowClosed ⌈α * n⌉₊ A → WindowClosed ⌈α * n⌉₊ B →
      α * n.factorial ≤ (A.toFinset.card : ℝ) →
      α * n.factorial ≤ (B.toFinset.card : ℝ) →
      β * n.factorial ≤ ((A ∩ B).toFinset.card : ℝ) :=
  question4_of positive_window α hα

end JLL
