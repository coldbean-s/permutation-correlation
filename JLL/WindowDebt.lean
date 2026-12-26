import JLL.WindowLegal

/-!
## Simulating unrestricted improvements with fixed end buffers

Write `v` for the intended word and `h` for the physically reached word.
An outstanding obligation at level `k` is a site whose current colour
exceeds `k` and whose intended colour is at most `k`. As long as the
number of obligations at level `k` exceeds that at `k+1`, at least one
of the former sites has current colour exactly `k+1`.
-/

namespace JLL.Window
open Finset

variable {n : ℕ} {v h : Fin n → ℕ} {i j : Fin n} {k b : ℕ}

/-- Sites still requiring a downward crossing of level `k`. -/
def due (v h : Fin n → ℕ) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => v i ≤ k ∧ k < h i)

lemma mem_due : i ∈ due v h k ↔ v i ≤ k ∧ k < h i := by simp [due]

lemma donor (hv : (due v h (k + 1)).card < (due v h k).card) :
    ∃ i, v i ≤ k ∧ h i = k + 1 := by
  by_contra! hnone
  refine not_le.mpr hv (card_le_card (fun i hi => ?_))
  obtain ⟨ha, hb⟩ := mem_due.mp hi
  exact mem_due.mpr ⟨by omega, by have := hnone i ha; omega⟩

/-- One legal exchange clears exactly one obligation. -/
lemma pay (hi : h i = h j + 1) (hv : v i ≤ h j)
    (hj : h j < v j) (k : ℕ) :
    (due v h k).card = (due v (h ∘ Equiv.swap i j) k).card + (if k = h j then 1 else 0) := by
  by_cases he : k = h j
  · subst k
    have hset : due v h (h j) = insert i (due v (h ∘ Equiv.swap i j) (h j)) := by
      ext x
      rw [mem_insert, mem_due, mem_due, Function.comp_apply]
      by_cases hxi : x = i
      · subst x
        simp [hv, hi]
      by_cases hxj : x = j
      · subst x
        simp [hxi, not_le.mpr hj]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, or_iff_right hxi]
    have hn : i ∉ due v (h ∘ Equiv.swap i j) (h j) := by simp [mem_due]
    rw [hset, card_insert_of_not_mem hn, if_pos rfl]
  · rw [if_neg he, add_zero]
    congr 1
    ext x
    rw [mem_due, mem_due, Function.comp_apply]
    by_cases hxi : x = i
    · subst x; rw [Equiv.swap_apply_left]; omega
    by_cases hxj : x = j
    · subst x; rw [Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- Moving the intended large colour to the right opens one obligation at
each intervening level. The right site itself has no obligation. -/
lemma borrow (hinv : v j < v i) (hi : v i ≤ h i) (hj : h j = v j) (k : ℕ) :
    (due (v ∘ Equiv.swap i j) h k).card =
      (due v h k).card + (if h j ≤ k ∧ k < v i then 1 else 0) := by
  by_cases he : h j ≤ k ∧ k < v i
  · have hset : due (v ∘ Equiv.swap i j) h k = insert i (due v h k) := by
      ext x
      rw [mem_insert, mem_due, mem_due, Function.comp_apply]
      by_cases hxi : x = i
      · subst x
        rw [Equiv.swap_apply_left]
        omega
      by_cases hxj : x = j
      · subst x; rw [Equiv.swap_apply_right]; omega
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, or_iff_right hxi]
    have hn : i ∉ due v h k := fun hmem => not_le.mpr he.2 (mem_due.mp hmem).1
    rw [hset, card_insert_of_not_mem hn, if_pos he]
  · rw [if_neg he, add_zero]
    congr 1
    ext x
    rw [mem_due, mem_due, Function.comp_apply]
    by_cases hxi : x = i
    · subst x; rw [Equiv.swap_apply_left]; omega
    by_cases hxj : x = j
    · subst x; rw [Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

def stock (b k : ℕ) := b - (k + 1)

/-- `Agrees S v h` permits positive obligations only in `S`. -/
def Agrees (S : Finset (Fin n)) (v h : Fin n → ℕ) : Prop :=
  ∀ i, v i ≤ h i ∧ (v i < h i → i ∈ S)

variable {S : Finset (Fin n)}

lemma Agrees.eq_of_not_mem (hv : Agrees S v h) (hi : i ∉ S) : h i = v i :=
  le_antisymm (le_of_not_gt (fun hgt => hi ((hv i).2 hgt))) (hv i).1

/-- Raise the right endpoint one colour at a time. At the moving level
there is always a donor because the prescribed stocks strictly decrease. -/
lemma lift_right {h : Fin n → ℕ} (hs : ∀ i ∈ S, i < j) (hb : v j < b) (hj : h j ≤ v j)
    (ha : ∀ i, i ≠ j → v i ≤ h i ∧ (v i < h i → i ∈ S))
    (hd : ∀ k, (due v h k).card = stock b k + (if h j ≤ k ∧ k < v j then 1 else 0)) :
    ∃ z, LegalReach h z ∧ Agrees S v z ∧ ∀ k, (due v z k).card = stock b k := by
  rcases hj.eq_or_lt with he | hlt
  · refine ⟨h, .refl, fun i => ?_, fun k => ?_⟩
    · by_cases hi : i = j
      · subst i; simp [he]
      exact ha i hi
    · rw [hd, if_neg (by omega), add_zero]
  · have hav : (due v h (h j + 1)).card < (due v h (h j)).card := by
      rw [hd, hd]
      unfold stock
      split_ifs <;> omega
    obtain ⟨i, hvi, hhi⟩ := donor hav
    have hij : i ≠ j := by rintro rfl; omega
    have him : i ∈ S := (ha i hij).2 (by omega)
    have hnext : (h ∘ Equiv.swap i j) j = h j + 1 := by
      rw [Function.comp_apply, Equiv.swap_apply_right, hhi]
    have ha' : ∀ x, x ≠ j → v x ≤ (h ∘ Equiv.swap i j) x ∧
        (v x < (h ∘ Equiv.swap i j) x → x ∈ S) := by
      intro x hx
      by_cases hxi : x = i
      · subst x
        rw [Function.comp_apply, Equiv.swap_apply_left]
        exact ⟨hvi, fun _ => him⟩
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxi hx]
      exact ha x hx
    have hd' : ∀ k, (due v (h ∘ Equiv.swap i j) k).card =
        stock b k + (if (h ∘ Equiv.swap i j) j ≤ k ∧ k < v j then 1 else 0) := by
      intro k
      have hp := pay hhi hvi hlt k
      rw [hd] at hp
      rw [hnext]
      split_ifs at * <;> omega
    obtain ⟨z, hz, ha'', hd''⟩ := lift_right (h := h ∘ Equiv.swap i j) hs hb (by rw [hnext]; omega) ha' hd'
    exact ⟨z, (LegalReach.refl.step (hs _ him) hhi).trans hz, ha'', hd''⟩
termination_by v j - h j
decreasing_by rw [hnext]; omega

end JLL.Window
