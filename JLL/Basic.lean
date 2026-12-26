import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Fin

/-! Basic conventions. A permutation sends positions to entries. All indices start at zero. -/
open Finset
open scoped BigOperators
noncomputable section
namespace JLL
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def allowed (d : Fin n → Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ i, σ i ≤ d i)

def block (l r : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ i, i ∉ Icc l r → σ i = i)

def avgI (l r : Fin n) (f : P n → ℝ) (x : P n) : ℝ :=
  (∑ s ∈ block l r, f (x * s)) / (block l r).card

def Down (f : P n → ℝ) : Prop :=
  ∀ (σ : P n) (i j : Fin n), i < j → σ j < σ i → f σ ≤ f (σ * Equiv.swap i j)

def Closed (A : Set (P n)) : Prop :=
  ∀ (σ : P n) (i j : Fin n), i < j → σ j < σ i → σ ∈ A → σ * Equiv.swap i j ∈ A

def PosAssoc (w : P n → ℝ) : Prop :=
  ∀ A B : Set (P n), Closed A → Closed B →
  (∑ σ, A.indicator w σ) * (∑ σ, B.indicator w σ) ≤
    (∑ σ, w σ) * (∑ σ, (A ∩ B).indicator w σ)

end JLL
