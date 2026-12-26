import JLL.PrepareEdge
import JLL.BoundaryBase

/-!
# Preparing identical boundary patterns

A word satisfying the four stock conditions can acquire any prescribed patterns
in the two strips. The construction affects only a bounded set of values in the
permutation. In particular it leaves the inverse permutation fixed at every
site in the central interval.
-/

namespace JLL.Window
open Finset
variable {n b m L S : ℕ} {c : Fin n → ℕ} {σ : P n} {A : Set (P n)}

namespace Preparation

def offset (rev : Bool) (i : Fin n) : ℕ := if rev then n - 1 - i.val else i.val

def strip (n : ℕ) (rev : Bool) (l N : ℕ) : Finset (Fin n) :=
  univ.filter fun i => l ≤ offset rev i ∧ offset rev i < l + N

lemma mem_strip {rev : Bool} {i : Fin n} {l N : ℕ} :
    i ∈ strip n rev l N ↔ l ≤ offset rev i ∧ offset rev i < l + N := by
  simp [strip]

lemma strip_le (n : ℕ) (rev : Bool) (l N : ℕ) : (strip n rev l N).card ≤ N := by
  apply le_trans (b := (range N).card) _ (card_range N).le
  refine card_le_card_of_injOn (fun i => offset rev i - l) ?_ ?_
  · intro i hi
    have := mem_strip.mp hi
    apply mem_range.mpr
    change offset rev i - l < N
    omega
  · intro i hi j hj he
    have hi' := mem_strip.mp hi
    have hj' := mem_strip.mp hj
    change offset rev i - l = offset rev j - l at he
    have he' : offset rev i = offset rev j := by omega
    unfold offset at he'
    split at he' <;> omega

lemma strip_before (rev : Bool) {l N r M : ℕ} (h : l + N ≤ r) :
    ∀ i ∈ strip n rev l N, ∀ j ∈ strip n rev r M, before rev i j := by
  intro i hi j hj
  have h₁ := (mem_strip.mp hi).2
  have h₂ := (mem_strip.mp hj).1
  cases rev <;> simp [offset, before] at h₁ h₂ ⊢ <;> omega

lemma not_bad_stock {l N : ℕ} (hg : σ ∉ bad b m l N c) (rev : Bool) :
    ∀ k < b, m ≤ stock c σ (strip n rev l N) k := by
  intro k hk
  apply le_of_not_gt
  intro h
  apply hg
  refine ⟨k, hk, ?_⟩
  unfold stock strip at h
  rw [filter_filter] at h
  cases rev
  · left
    simpa [offset, and_assoc] using h
  · right
    have he : ∀ i : Fin n, (l ≤ offset true i ∧ offset true i < l + N) ↔
        n ≤ i.val + (l + N) ∧ i.val + l < n := by
      intro i
      simp [offset]
      omega
    simpa only [he, and_assoc] using h

lemma prepare_side (hb : 2 ≤ b) (hc : ∀ i, c i < b) (ha : LegalClosed c A) (hσ : σ ∈ A)
    (p : Fin n → ℕ) (hp : ∀ i, p i < b) (rev : Bool)
    (hF : ∀ k < b, m ≤ stock c σ (strip n rev 0 L) k)
    (hE : ∀ k < b, L+m ≤ stock c σ (strip n rev (L+m) S) k) :
    ∃ τ ∈ A,
      (∀ i, offset rev i < L → word c τ i = if rev then b-1 else 0) ∧
      (∀ i, L ≤ offset rev i → offset rev i < L+m → word c τ i = p i) ∧
      ∀ l, L+m+S ≤ offset rev l → τ⁻¹ l = σ⁻¹ l := by
  obtain ⟨τ, hτ, ht, hq, hfix⟩ := flank hb hc ha hσ p hp rev
    (strip n rev 0 L) (strip n rev L m) (strip n rev (L+m) S)
    (strip_before rev (by omega)) (strip_before rev (by omega)) (strip_before rev (by omega))
    (fun k hk => (strip_le _ _ _ _).trans (hF k hk))
    (fun k hk => (Nat.add_le_add (strip_le _ _ _ _) (strip_le _ _ _ _)).trans (hE k hk))
  refine ⟨τ, hτ, fun i hi => ht i (mem_strip.mpr ⟨by omega, by omega⟩),
    fun i hi hi' => hq i (mem_strip.mpr ⟨hi, hi'⟩), ?_⟩
  intro l hl
  apply hfix l <;> rw [mem_strip] <;> omega

end Preparation

open Preparation

/-- Force the prescribed boundary patterns inside a legally closed family.
Outside the two affected intervals even the original position of each value is
preserved. -/
theorem prepare (hb : 2 ≤ b) (hn : 2*(L+m+S) ≤ n)
    (hc : ∀ i, c i < b) (ha : LegalClosed c A) (hσ : σ ∈ A)
    (hg : σ ∉ bad b m 0 L c ∪ bad b (L+m) (L+m) S c)
    (p : Fin n → ℕ) (hp : ∀ i, p i < b) :
    ∃ τ ∈ A, (∀ i : Fin n, L+m+S ≤ i.val → i.val + (L+m+S) < n → τ⁻¹ i = σ⁻¹ i) ∧
      (∀ i : Fin n, i.val < L → word c τ i = 0) ∧
      (∀ i : Fin n, n ≤ i.val + L → word c τ i = b-1) ∧
      (∀ i : Fin n, (L ≤ i.val ∧ i.val < L+m) ∨
        (n ≤ i.val + (L+m) ∧ i.val + L < n) → word c τ i = p i) := by
  have hg₁ : σ ∉ bad b m 0 L c := fun h => hg (.inl h)
  have hg₂ : σ ∉ bad b (L+m) (L+m) S c := fun h => hg (.inr h)
  obtain ⟨ρ, hρ, hleft, hleftp, hfix⟩ := prepare_side hb hc ha hσ p hp false
    (not_bad_stock hg₁ false) (not_bad_stock hg₂ false)
  have hsame {l N : ℕ} (h : l + N ≤ L+m+S) :
      ∀ i ∈ strip n true l N, ρ⁻¹ i = σ⁻¹ i := by
    intro i hi
    have h' := (mem_strip.mp hi).2
    apply hfix
    simp [offset] at h' ⊢
    omega
  have hFr : ∀ k < b, m ≤ stock c ρ (strip n true 0 L) k := by
    intro k hk
    rw [stock_eq (hsame (by omega))]
    exact not_bad_stock hg₁ true k hk
  have hEr : ∀ k < b, L+m ≤ stock c ρ (strip n true (L+m) S) k := by
    intro k hk
    rw [stock_eq (hsame (by omega))]
    exact not_bad_stock hg₂ true k hk
  obtain ⟨τ, hτ, hright, hrightp, hfix'⟩ := prepare_side hb hc ha hρ p hp true hFr hEr
  simp only [offset, Bool.false_eq_true, if_false, if_true] at hleft hleftp hfix hright hrightp hfix'
  refine ⟨τ, hτ, ?_, ?_, ?_, ?_⟩
  · intro i hi hi'
    exact (hfix' i (by omega)).trans (hfix i hi)
  · intro i hi
    exact (congrArg c (hfix' i (by omega))).trans (hleft i hi)
  · intro i hi
    exact hright i (by omega)
  · intro i hi
    rcases hi with h | h
    · exact (congrArg c (hfix' i (by omega))).trans (hleftp i h.1 h.2)
    · exact hrightp i (by omega) (by omega)

end JLL.Window
