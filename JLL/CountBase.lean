import Mathlib.Tactic

/-! The multiplicity of a sorted deadline list in the two-pass expansion. -/
open Finset
noncomputable section
namespace JLL
variable {n : ℕ}

def multiplicity (d : Fin n → Fin n) : ℝ :=
  ∏ j, ((univ.filter (fun i => d i = j)).card.factorial : ℝ)

theorem multiplicity_pos (d : Fin n → Fin n) : 0 < multiplicity d := by
  exact Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

end JLL
