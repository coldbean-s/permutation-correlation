import JLL.WindowLegal

/-!
# Preparing fixed colours at designated sites

Each target site can be moved monotonically through a sequence of consecutive
colours. Along this sequence no supply colour is used twice. Thus the number of
target sites is a sufficient initial stock of each colour, independently of the
number of colours.
-/

namespace JLL.Window.Preparation
open Finset
variable {n b : ℕ} {c : Fin n → ℕ} {σ : P n} {A : Set (P n)}
  {E : Finset (Fin n)} {i j : Fin n}

def stock (c : Fin n → ℕ) (σ : P n) (E : Finset (Fin n)) (k : ℕ) : ℕ :=
  (E.filter fun l => word c σ l = k).card

lemma off_swap (σ : P n) {l : Fin n} (hi : l ≠ i) (hj : l ≠ j) :
    (Equiv.swap i j * σ)⁻¹ l = σ⁻¹ l := by
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma stock_swap (hi : i ∉ E) (hj : j ∈ E) (k : ℕ) :
    stock c σ E k ≤ stock c (Equiv.swap i j * σ) E k +
      if k = word c σ j then 1 else 0 := by
  have hfix (l : Fin n) (hl : l ∈ E) (hne : l ≠ j) :
      word c (Equiv.swap i j * σ) l = word c σ l := by
    unfold word
    rw [off_swap σ (show l ≠ i from fun e => hi (e ▸ hl)) hne]
  unfold stock
  by_cases hk : k = word c σ j
  · have hm : j ∈ E.filter fun l => word c σ l = k := mem_filter.mpr ⟨hj, hk.symm⟩
    rw [if_pos hk, ← card_erase_add_one hm]
    refine Nat.add_le_add_right (card_le_card fun l hl => ?_) _
    obtain ⟨hne, hl⟩ := mem_erase.mp hl
    obtain ⟨hl, he⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl, (hfix l hl hne).trans he⟩
  · rw [if_neg hk, add_zero]
    apply card_le_card
    intro l hl
    obtain ⟨hl, he⟩ := mem_filter.mp hl
    have hne : l ≠ j := by rintro rfl; exact hk he.symm
    exact mem_filter.mpr ⟨hl, (hfix l hl hne).trans he⟩

/-- Number of times colour k will be drawn on the monotone path from x to t. -/
def demand (x t k : ℕ) : ℕ :=
  if (x < k ∧ k ≤ t) ∨ (t ≤ k ∧ k < x) then 1 else 0

private lemma demand_step {x y t : ℕ}
    (h : (x < t ∧ y = x+1) ∨ (t < x ∧ y+1 = x)) (k : ℕ) :
    demand x t k = demand y t k + if k = y then 1 else 0 := by
  unfold demand
  split_ifs <;> omega

def located (i j : Fin n) (x t : ℕ) : Prop :=
  (x < t → j < i) ∧ (t < x → i < j)

lemma move_one {σ : P n} (hc : ∀ i, c i < b) (ha : LegalClosed c A)
    (hi : i ∉ E) (t m : ℕ) (ht : t < b)
    (hσ : σ ∈ A) (hdir : ∀ j ∈ E, located i j (word c σ i) t)
    (hs : ∀ k < b, m + demand (word c σ i) t k ≤ stock c σ E k) :
    ∃ τ ∈ A, word c τ i = t ∧ (∀ k < b, m ≤ stock c τ E k) ∧
      ∀ l, l ≠ i → l ∉ E → τ⁻¹ l = σ⁻¹ l := by
  by_cases he : word c σ i = t
  · exact ⟨σ, hσ, he, fun k hk => (Nat.le_add_right _ _).trans (hs k hk), by intros; rfl⟩
  let x := word c σ i
  have hx : x < b := hc _
  let y := if x < t then x+1 else x-1
  have hstep : (x < t ∧ y = x+1) ∨ (t < x ∧ y+1 = x) := by
    change x ≠ t at he
    unfold y
    split <;> omega
  have hy : y < b := by omega
  have hs' := hs y hy
  rw [demand_step hstep, if_pos rfl] at hs'
  have hpos : 0 < stock c σ E y := by omega
  obtain ⟨j, hj⟩ := card_pos.mp hpos
  obtain ⟨hj, hw⟩ := mem_filter.mp hj
  let ρ := Equiv.swap i j * σ
  have hρ : ρ ∈ A := by
    have hd := hdir j hj
    rcases hstep with h | h
    · unfold ρ
      rw [Equiv.swap_comm]
      exact ha.2 σ j i (hd.1 h.1) (hw.trans h.2) hσ
    · exact ha.2 σ i j (hd.2 h.1) (by rw [hw]; exact h.2.symm) hσ
  have hy' : word c ρ i = y := by simp [ρ, word_swap, hw]
  have hdir' : ∀ j ∈ E, located i j (word c ρ i) t := by
    rw [hy']
    intro j hj
    have h := hdir j hj
    change located i j x t at h
    exact ⟨fun _ => h.1 (by omega), fun _ => h.2 (by omega)⟩
  have hsρ : ∀ k < b, m + demand (word c ρ i) t k ≤ stock c ρ E k := by
    rw [hy']
    intro k hk
    have h₁ := hs k hk
    have h₂ := stock_swap (c := c) (σ := σ) hi hj k
    rw [demand_step hstep] at h₁
    rw [hw] at h₂
    change _ ≤ stock c (Equiv.swap i j * σ) E k
    omega
  obtain ⟨τ, hτ, heq, hsτ, hfix⟩ := move_one hc ha hi t m ht hρ hdir' hsρ
  refine ⟨τ, hτ, heq, hsτ, fun l hli hl => (hfix l hli hl).trans ?_⟩
  exact off_swap σ hli (fun e => hl (e.symm ▸ hj))
termination_by (word c σ i - t) + (t - word c σ i)
decreasing_by
  rw [hy']
  change (y - t) + (t - y) < (x - t) + (t - x)
  omega

lemma move_many (hc : ∀ i, c i < b) (ha : LegalClosed c A) (hσ : σ ∈ A)
    (T E : Finset (Fin n)) (m : ℕ) (p : Fin n → ℕ) (hp : ∀ i, p i < b)
    (hne : ∀ i ∈ T, i ∉ E)
    (hdir : ∀ i ∈ T, ∀ j ∈ E, located i j (word c σ i) (p i))
    (hs : ∀ k < b, m + T.card ≤ stock c σ E k) :
    ∃ τ ∈ A, (∀ i ∈ T, word c τ i = p i) ∧ (∀ k < b, m ≤ stock c τ E k) ∧
      ∀ l, l ∉ T → l ∉ E → τ⁻¹ l = σ⁻¹ l := by
  induction T using Finset.induction_on generalizing σ with
  | empty => exact ⟨σ, hσ, by simp, by simpa using hs, by intros; rfl⟩
  | @insert i T hi ih =>
    have hi' := mem_insert_self i T
    have hE := hne i hi'
    have hs' : ∀ k < b, (m + T.card) + demand (word c σ i) (p i) k ≤ stock c σ E k := by
      intro k hk
      have h := hs k hk
      rw [card_insert_of_not_mem hi] at h
      unfold demand
      split <;> omega
    obtain ⟨ρ, hρ, heq, hstock, hfix⟩ :=
      move_one hc ha hE (p i) _ (hp i) hσ (hdir i hi') hs'
    have hne' : ∀ k ∈ T, k ∉ E := fun k hk => hne k (mem_insert_of_mem hk)
    have hdir' : ∀ k ∈ T, ∀ j ∈ E, located k j (word c ρ k) (p k) := by
      intro k hk
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      rw [show word c ρ k = word c σ k from congrArg c (hfix k hki (hne' k hk))]
      exact hdir k (mem_insert_of_mem hk)
    obtain ⟨τ, hτ, heq', hsτ, hfix'⟩ := ih hρ hne' hdir' hstock
    refine ⟨τ, hτ, ?_, hsτ, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk'
      · exact (congrArg c (hfix' _ hi hE)).trans heq
      · exact heq' k hk'
    · intro k hk hkE
      rw [mem_insert, not_or] at hk
      exact (hfix' k hk.2 hkE).trans (hfix k hk.1 hkE)

lemma stock_eq {τ : P n} (h : ∀ l ∈ E, τ⁻¹ l = σ⁻¹ l) (k : ℕ) :
    stock c τ E k = stock c σ E k := by
  unfold stock
  exact congrArg Finset.card (filter_congr fun l hl => by simp [word, h l hl])

end JLL.Window.Preparation
