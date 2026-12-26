import JLL.PrepareBase

/-!
# Preparing one boundary

The outside region F supplies colours to the prescribed strip T in the first
pass. In the second pass the inside region E supplies the remaining colours,
then supplies all colours needed to make F constant. Reversing the ordering
of both sites and colours gives the same argument at the other end.
-/

namespace JLL.Window.Preparation
open Finset
variable {n b : ℕ} {c : Fin n → ℕ} {σ : P n} {A : Set (P n)}

def before (rev : Bool) (i j : Fin n) : Prop := if rev then j < i else i < j

lemma before.ne {rev : Bool} {i j : Fin n} (h : before rev i j) : i ≠ j := by
  unfold before at h
  split at h <;> omega

lemma flank (hb : 2 ≤ b) (hc : ∀ i, c i < b) (ha : LegalClosed c A) (hσ : σ ∈ A)
    (p : Fin n → ℕ) (hp : ∀ i, p i < b) (rev : Bool)
    (F T E : Finset (Fin n))
    (hFT : ∀ i ∈ F, ∀ j ∈ T, before rev i j)
    (hFE : ∀ i ∈ F, ∀ j ∈ E, before rev i j)
    (hTE : ∀ i ∈ T, ∀ j ∈ E, before rev i j)
    (hF : ∀ k < b, T.card ≤ stock c σ F k)
    (hE : ∀ k < b, F.card + T.card ≤ stock c σ E k) :
    ∃ τ ∈ A, (∀ i ∈ F, word c τ i = if rev then b-1 else 0) ∧
      (∀ i ∈ T, word c τ i = p i) ∧
      ∀ l, l ∉ F → l ∉ T → l ∉ E → τ⁻¹ l = σ⁻¹ l := by
  let q := fun i => if rev then min (p i) (word c σ i) else max (p i) (word c σ i)
  have hq (i) : q i < b := by
    have hw : word c σ i < b := hc _
    have := hp i
    unfold q
    split <;> omega
  have h₁ : ∀ i ∈ T, ∀ j ∈ F, located i j (word c σ i) (q i) := by
    intro i hi j hj
    have h := hFT j hj i hi
    cases rev <;> simp only [located, before, q, Bool.false_eq_true, if_false, if_true] at * <;>
      constructor <;> intro <;> omega
  obtain ⟨ρ, hρ, hqρ, _, hfixρ⟩ := move_many hc ha hσ T F 0 q hq
    (fun i hi hi' => (hFT i hi' i hi).ne rfl) h₁ (by simpa using hF)
  have h₂ : ∀ i ∈ T, ∀ j ∈ E, located i j (word c ρ i) (p i) := by
    intro i hi j hj
    rw [hqρ i hi]
    have h := hTE i hi j hj
    cases rev <;> simp only [located, before, q, Bool.false_eq_true, if_false, if_true] at * <;>
      constructor <;> intro <;> omega
  have hE' : ∀ k < b, F.card + T.card ≤ stock c ρ E k := by
    have he : ∀ l ∈ E, ρ⁻¹ l = σ⁻¹ l := fun l hl =>
      hfixρ l (fun h => (hTE l h l hl).ne rfl) (fun h => (hFE l h l hl).ne rfl)
    intro k hk
    rw [stock_eq he]
    exact hE k hk
  obtain ⟨υ, hυ, hpυ, hEυ, hfixυ⟩ := move_many hc ha hρ T E F.card p hp
    (fun i hi hi' => (hTE i hi i hi').ne rfl) h₂ hE'
  let t : ℕ := if rev then b-1 else 0
  have ht : t < b := by unfold t; split <;> omega
  have h₃ : ∀ i ∈ F, ∀ j ∈ E, located i j (word c υ i) t := by
    intro i hi j hj
    have hw : word c υ i < b := hc _
    have h := hFE i hi j hj
    cases rev <;> simp only [located, before, t, Bool.false_eq_true, if_false, if_true] at * <;>
      constructor <;> intro <;> omega
  obtain ⟨τ, hτ, htτ, _, hfixτ⟩ := move_many hc ha hυ F E 0 (fun _ => t) (fun _ => ht)
    (fun i hi hi' => (hFE i hi i hi').ne rfl) h₃ (by simpa using hEυ)
  refine ⟨τ, hτ, htτ, ?_, ?_⟩
  · intro i hi
    exact (congrArg c (hfixτ i (fun h => (hFT i h i hi).ne rfl)
      (fun h => (hTE i hi i h).ne rfl))).trans (hpυ i hi)
  · intro l hf ht' he
    exact (hfixτ l hf he).trans ((hfixυ l ht' he).trans (hfixρ l ht' hf))

end JLL.Window.Preparation
