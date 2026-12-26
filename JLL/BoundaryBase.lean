import JLL.WindowReduce

/-! Failure of a multiplicity requirement in two reflected intervals. -/
namespace JLL.Window
open Finset
variable {n : ℕ}

def bad (b m l L : ℕ) (c : Fin n → ℕ) : Set (P n) :=
  {σ | ∃ k < b,
    (univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < l + L ∧ word c σ i = k)).card < m ∨
    (univ.filter (fun i : Fin n => n ≤ i.val + (l + L) ∧ i.val + l < n ∧
      word c σ i = k)).card < m}

end JLL.Window
