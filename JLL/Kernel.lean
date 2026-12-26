import JLL.BlockBase

/-! A list of interval shuffles acts on test functions by composition. -/
noncomputable section
namespace JLL
variable {n : ℕ}

def K (d : Fin n → Fin n) (L : List (Fin n)) (f : P n → ℝ) : P n → ℝ :=
  L.foldr (fun i g => avgI i (d i) g) f

def passes (d : Fin n → Fin n) (f : P n → ℝ) : ℝ :=
  K d (List.finRange n ++ (List.finRange n).reverse) f 1

end JLL
