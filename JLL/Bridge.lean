import JLL.Prepare
import JLL.Small
import JLL.Inside
import JLL.Boundary

/-! From the buffer simulation to a lower bound for the intersection.
A common output is essential: a word in two unrestricted closures may have
different witnesses. The transformation depends only on the common word. -/
namespace JLL.Window
open Finset
noncomputable section
variable {n b L S : ℕ} {c : Fin n → ℕ} {A B : Set (P n)} {p : Fin n → ℕ}

def pad (b L : ℕ) (p : Fin n → ℕ) (i : Fin n) :=
  if i.val < L then 0 else if n ≤ i.val + L then b-1 else p i

def enlarged (c : Fin n → ℕ) (b L : ℕ) (p : Fin n → ℕ) (A : Set (P n)) :=
  hull c (core n (L+b*b)) (pad b L p) A

def Supports (b L : ℕ) (p : Fin n → ℕ) (T : (Fin n → ℕ) → (Fin n → ℕ)) :=
  ∀ u x, (∀ i, u i < b) →
    (∀ i : Fin n, (L ≤ i.val ∧ i.val < L+b*b) ∨
      (n ≤ i.val + (L+b*b) ∧ i.val + L < n) → u i = p i) →
    Reach (core n (L+b*b)) u x → LegalReach u (T x)

lemma output {T : (Fin n → ℕ) → (Fin n → ℕ)}
    (hn : 2*(L+b*b) < n) (hc : Balanced b c) (hA : LegalClosed c A)
    (ht : Supports b L p T) {σ : P n} (h : σ ∈ enlarged c b L p A) :
    ∃ τ ∈ A, word c τ = T (word c σ) := by
  obtain ⟨τ, ha, hp, hr⟩ := h
  refine hA.image ha (ht _ _ (fun i => hc.2.1 _) ?_ hr)
  intro i hi
  have ho : i ∉ core n (L+b*b) := by simp [core]; omega
  rw [hp i ho, pad, if_neg (by omega), if_neg (by omega)]

lemma contract {T : (Fin n → ℕ) → (Fin n → ℕ)}
    (hn : 2*(L+b*b) < n) (hc : Balanced b c) (hA : LegalClosed c A) (hB : LegalClosed c B)
    (hi : ∀ x i, L+b*b ≤ i.val → i.val + (L+b*b) < n → T x i = x i)
    (ht : Supports b L p T) :
    prob (enlarged c b L p A) * prob (enlarged c b L p B) ≤
      loss (L+b*b) * prob (A ∩ B) := by
  refine (hull_assoc hc.1 hn).trans ?_
  refine change_bound (c := c) (B := A ∩ B) (fun σ τ he h => ⟨hA.1 σ τ he h.1, hB.1 σ τ he h.2⟩) _ ?_
  intro σ h
  obtain ⟨τ, ha, he⟩ := output hn hc hA ht h.1
  obtain ⟨ρ, hb, he'⟩ := output hn hc hB ht h.2
  refine ⟨τ, ⟨ha, hB.1 ρ τ (he'.trans he.symm) hb⟩, ?_⟩
  intro i hmem
  have hi' := (mem_filter.mp hmem).2
  rw [he, hi _ i hi'.1 hi'.2]


lemma expand (hb : 2 ≤ b) (hn : 2*(L+b*b+S) ≤ n) (hc : Balanced b c)
    (hA : LegalClosed c A) (hp : ∀ i, p i < b) {δ : ℝ}
    (hbad : prob (bad b (b*b) 0 L c ∪ bad b (L+b*b) (L+b*b) S c) ≤ δ/2)
    (hδ : δ ≤ prob A) :
    δ/2 / loss (L+b*b+S) ≤ prob (enlarged c b L p A) := by
  let F := bad b (b*b) 0 L c ∪ bad b (L+b*b) (L+b*b) S c
  have hd : δ/2 ≤ prob (A \ F) := by
    have ha : prob A ≤ prob ((A \ F) ∪ F) := by
      apply mean_le
      intro σ
      by_cases hs : σ ∈ A
      · have he : σ ∈ (A \ F) ∪ F := by by_cases h : σ ∈ F; exact .inr h; exact .inl ⟨hs,h⟩
        rw [one_mem hs, one_mem he]
      rw [one_nmem hs]
      exact one_nonneg _ _
    have h := ha.trans (Boundary.union_le _ _)
    change prob F ≤ δ/2 at hbad
    linarith
  rw [div_le_iff₀ (loss_pos _), mul_comm]
  refine hd.trans (change_bound (B := enlarged c b L p A) (c := c) hull_sat _ ?_)
  intro σ hσ
  obtain ⟨τ, ht, he, hl, hr, hm⟩ := prepare hb hn hc.2.1 hA hσ.1 hσ.2 p hp
  refine ⟨τ, ⟨τ, ht, ?_, Reach.refl⟩, ?_⟩
  · intro i h
    simp only [core, mem_filter, mem_univ, true_and] at h
    unfold pad
    split_ifs with h₁ h₂
    · exact hl i h₁
    · exact hr i h₂
    exact hm i (by omega)
  intro i h
  have h' := (mem_filter.mp h).2
  exact congrArg c (he i h'.1 h'.2).symm


/-- The only losses here are incurred in the prescribed exterior and its supply
zones. They depend on b and the target density, not on the word length. -/
theorem word_bound (hbfr : ∀ {n b L : ℕ}, 2 ≤ b → 2*(L+b*b) < n → BufferSpec n b L) :
    WordEstimate := by
  intro b hb δ hd
  have hhalf : 0 < δ/2 := by positivity
  obtain ⟨L, S, N, hL, hS, hN, hgood⟩ := boundary b (b*b) hb (δ/2) hhalf
  let q := δ/2 / loss (L+b*b+S)
  have hq : 0 < q := div_pos hhalf (loss_pos _)
  have hl := loss_pos (L+b*b)
  refine ⟨min (1 / (N.factorial : ℝ)) (q*q / loss (L+b*b)), by positivity, ?_⟩
  intro n c hc A B hA hB ha hb'
  rcases le_or_gt n N with hn|hn
  · exact min_le_of_left_le (small n N b hn c hc δ hd A B hA hB ha hb')
  have he : 2*(L+b*b) < n := by omega
  obtain ⟨p, hp, T, hi, ht⟩ := hbfr hb he
  have hs := hgood n hn.le c hc
  have h₁ : q ≤ prob (enlarged c b L p A) :=
    expand hb (hN.trans hn.le) hc hA hp hs ha
  have h₂ : q ≤ prob (enlarged c b L p B) :=
    expand hb (hN.trans hn.le) hc hB hp hs hb'
  apply min_le_of_right_le
  rw [div_le_iff₀ hl, mul_comm (prob (A ∩ B))]
  exact (mul_le_mul h₁ h₂ hq.le (prob_nonneg _)).trans (contract he hc hA hB hi ht)
end
end JLL.Window
