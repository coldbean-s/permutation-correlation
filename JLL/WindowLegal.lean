import JLL.WindowBase

/-!
## Legal exchanges and reserved sites

Both the physical colour word and the intermediate target are indexed by
the values of the permutation. A legal exchange sorts two inverted sites
whose colours differ by one.
-/

namespace JLL.Window
open Finset

variable {n : ℕ}

/-- Reachability by legal exchanges. -/
inductive LegalReach (u : Fin n → ℕ) : (Fin n → ℕ) → Prop
  | refl : LegalReach u u
  | step {v : Fin n → ℕ} {i j : Fin n} (h : LegalReach u v)
      (hij : i < j) (hw : v i = v j + 1) : LegalReach u (v ∘ Equiv.swap i j)

def lower (L : Finset (Fin n)) (u : Fin n → ℕ) (i : Fin n) :=
  if i ∈ L then u i - 1 else u i

def raise (R : Finset (Fin n)) (u : Fin n → ℕ) (i : Fin n) :=
  if i ∈ R then u i + 1 else u i

variable {u v x : Fin n → ℕ} {c : Fin n → ℕ} {σ τ : P n} {A : Set (P n)}

lemma LegalReach.trans (h : LegalReach u v) (h' : LegalReach v x) : LegalReach u x := by
  induction h' with
  | refl => exact h
  | step _ hij hw ih => exact ih.step hij hw

lemma word_swap (c : Fin n → ℕ) (σ : P n) (i j : Fin n) :
    word c (Equiv.swap i j * σ) = word c σ ∘ Equiv.swap i j := by
  funext k
  simp [word]

lemma LegalClosed.image (hA : LegalClosed c A) (hσ : σ ∈ A)
    (h : LegalReach (word c σ) v) : ∃ τ ∈ A, word c τ = v := by
  induction h with
  | refl => exact ⟨σ, hσ, rfl⟩
  | @step v i j _ hij hw ih =>
    obtain ⟨τ, hτ, hv⟩ := ih
    subst v
    exact ⟨_, hA.2 τ i j hij hw hτ, word_swap _ _ _ _⟩

lemma LegalClosed.mem_of_reach (hA : LegalClosed c A) (hσ : σ ∈ A)
    (h : LegalReach (word c σ) (word c τ)) : τ ∈ A := by
  obtain ⟨ρ, hρ, he⟩ := hA.image hσ h
  exact hA.1 ρ τ he hρ

end JLL.Window
