import JLL.WindowLegal
import JLL.Sorted

namespace JLL.Window
open Finset

/-- A fixed pattern on the two designated bands and a common transformation
that converts every unrestricted improvement of the middle into a legal one. -/
def BufferSpec (n b L : ℕ) : Prop :=
  ∃ p : Fin n → ℕ, (∀ i, p i < b) ∧ ∃ T : (Fin n → ℕ) → (Fin n → ℕ),
    (∀ x i, L + b*b ≤ i.val → i.val + (L + b*b) < n → T x i = x i) ∧
    (∀ u x, (∀ i, u i < b) →
      (∀ i : Fin n, (L ≤ i.val ∧ i.val < L + b*b) ∨
        (n ≤ i.val + (L + b*b) ∧ i.val + L < n) → u i = p i) →
      Reach (univ.filter (fun i : Fin n => L + b*b ≤ i.val ∧ i.val + (L + b*b) < n)) u x →
      LegalReach u (T x))

end JLL.Window
