import JLL.WindowDebt

/-! ## Paying off the outstanding obligations with the right buffer -/

namespace JLL.Window
open Finset

variable {n : ℕ} {v h : Fin n → ℕ} {i j : Fin n} {S R : Finset (Fin n)}

lemma raise_due (he : h j = v j) (k : ℕ) : due (raise {j} v) h k = due v h k := by
  ext i
  by_cases hi : i = j
  · subst i
    simp only [mem_due, raise, mem_singleton, if_true, he]
    omega
  simp [mem_due, raise, hi]

lemma raise_erase (v : Fin n → ℕ) (hj : j ∈ R) :
    raise (R.erase j) (raise {j} v) = raise R v := by
  funext i
  by_cases h : i = j
  · subst i; simp [raise, hj]
  simp [raise, h]

lemma smaller_buffer (v : Fin n → ℕ) (hj : j ∈ R) (k : ℕ) :
    (R.filter (fun i => v i = k)).card =
      ((R.erase j).filter (fun i => raise {j} v i = k)).card + (if k = v j then 1 else 0) := by
  have he : (R.erase j).filter (fun i => raise {j} v i = k) =
      (R.filter (fun i => v i = k)).erase j := by
    ext i
    by_cases h : i = j
    · subst i; simp
    simp [raise, h, and_assoc]
  rw [he]
  by_cases h : k = v j
  · rw [if_pos h, card_erase_add_one (mem_filter.mpr ⟨hj, h.symm⟩)]
  rw [if_neg h, add_zero, erase_eq_of_not_mem (by simp [Ne.symm h])]

/-- Use the remaining right site of largest colour. There are no higher
obligations left, so a donor at the required level is available. -/
lemma drain {R : Finset (Fin n)} {v h : Fin n → ℕ}
    (hs : ∀ i ∈ S, ∀ j ∈ R, i < j) (ha : Agrees S v h)
    (hd : ∀ k, (due v h k).card = (R.filter (fun i => v i = k)).card) :
    LegalReach h (raise R v) := by
  rcases R.eq_empty_or_nonempty with he | hn
  · subst R
    have hh : h = v := by
      funext i
      refine le_antisymm (le_of_not_gt (fun hgt => ?_)) (ha i).1
      have hpos : 0 < (due v h (v i)).card :=
        card_pos.mpr ⟨i, mem_due.mpr ⟨le_rfl, hgt⟩⟩
      simp [hd] at hpos
    have hr : raise ∅ v = v := by ext; simp [raise]
    rw [hh, hr]
    exact .refl
  obtain ⟨j, hj, hmax⟩ := exists_max_image R v hn
  have e : h j = v j :=
    ha.eq_of_not_mem (fun hj' => lt_irrefl _ (hs _ hj' _ hj))
  have hv : (due v h (v j + 1)).card < (due v h (v j)).card := by
    rw [hd, hd]
    have hem : R.filter (fun i => v i = v j + 1) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro i hi
      obtain ⟨hi', he⟩ := mem_filter.mp hi
      have := hmax i hi'
      omega
    rw [hem, card_empty]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
  obtain ⟨i, hi, hhi⟩ := donor hv
  have him : i ∈ S := (ha i).2 (by omega)
  have hij := hs _ him _ hj
  have hh : h i = h j + 1 := by omega
  have ht : Agrees S (raise {j} v) (h ∘ Equiv.swap i j) := by
    intro x
    by_cases hxi : x = i
    · subst x
      simp only [Function.comp_apply, Equiv.swap_apply_left, raise, mem_singleton,
        if_neg hij.ne, e]
      exact ⟨hi, fun _ => him⟩
    by_cases hxj : x = j
    · subst x; simp [raise, hhi]
    simpa only [raise, mem_singleton, if_neg hxj, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hxi hxj] using ha x
  have hd' : ∀ k, (due (raise {j} v) (h ∘ Equiv.swap i j) k).card =
      ((R.erase j).filter (fun i => raise {j} v i = k)).card := by
    intro k
    have hi' : raise {j} v i ≤ h j := by simpa [raise, hij.ne, e]
    have hj' : h j < raise {j} v j := by simp [raise, e]
    have hp := pay hh hi' hj' k
    rw [raise_due e, hd, smaller_buffer v hj, e] at hp
    exact Nat.add_right_cancel hp.symm
  rw [← raise_erase v hj]
  exact (LegalReach.refl.step hij hh).trans
    (drain (fun _ hx _ hy => hs _ hx _ (mem_erase.mp hy).2) ht hd')
termination_by R.card
decreasing_by exact card_erase_lt_of_mem hj

end JLL.Window
