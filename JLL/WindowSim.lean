import JLL.WindowDrain
import JLL.Sorted

/-!
## The fixed-buffer simulation theorem

Scan an unrestricted path in nondecreasing order of right endpoint. After
each step all remaining obligations are strictly to the left of that endpoint
or in the left buffer. This lets the same buffer stocks serve every step,
regardless of the number of steps or the length of the middle.
-/

namespace JLL.Window
open Finset

variable {n b r : ℕ} {L M R : Finset (Fin n)} {u v h x : Fin n → ℕ}
  {i j : Fin n}

def seen (L M : Finset (Fin n)) (r : ℕ) :=
  L ∪ M.filter (fun i => i.val < r)

lemma mem_seen : i ∈ seen L M r ↔ i ∈ L ∨ i ∈ M ∧ i.val < r := by simp [seen]

lemma lower_due (hleft : ∀ i ∈ L, 0 < u i) (k : ℕ) :
    due (lower L u) u k = L.filter (fun i => u i = k + 1) := by
  ext i
  rw [mem_due, mem_filter, lower]
  by_cases hi : i ∈ L
  · have := hleft i hi
    rw [if_pos hi, and_iff_right hi]; omega
  rw [if_neg hi]; exact iff_of_false (fun hh => not_le.mpr hh.2 hh.1) (fun hh => hi hh.1)

lemma lower_comp (v : Fin n → ℕ) (hi : i ∉ L) (hj : j ∉ L) :
    lower L (v ∘ Equiv.swap i j) = lower L v ∘ Equiv.swap i j := by
  ext k
  by_cases hki : k = i
  · subst k; simp [lower, hi, hj]
  by_cases hkj : k = j
  · subst k; simp [lower, hi, hj]
  simp [lower, Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma scan_step (hL : ∀ i ∈ L, ∀ j ∈ M, i < j)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i < j) (hr : r ≤ j.val)
    (hinv : v j < v i) (hb : v i < b)
    (ha : Agrees (seen L M r) v h)
    (hd : ∀ k, (due v h k).card = stock b k) :
    ∃ z, LegalReach h z ∧ Agrees (seen L M j.val) (v ∘ Equiv.swap i j) z ∧
      ∀ k, (due (v ∘ Equiv.swap i j) z k).card = stock b k := by
  have hs (x) (hx : x ∈ seen L M j.val) : x < j := by
    rcases mem_seen.mp hx with hl | ⟨_, hlt⟩
    · exact hL _ hl _ hj
    exact hlt
  have hsub : seen L M r ⊆ seen L M j.val := by
    intro y hy
    rw [mem_seen] at *
    exact hy.imp_right (fun hy => ⟨hy.1, hy.2.trans_le hr⟩)
  have he : h j = v j :=
    ha.eq_of_not_mem (fun hm => lt_irrefl _ (hs _ (hsub hm)))
  refine lift_right hs (by simpa using hb) (by simpa [he] using hinv.le) ?_ ?_
  · intro y hy
    by_cases hi' : y = i
    · subst y
      rw [Function.comp_apply, Equiv.swap_apply_left]
      exact ⟨hinv.le.trans (ha i).1, fun _ => mem_seen.mpr (.inr ⟨hi, hij⟩)⟩
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi' hy]
    exact ⟨(ha y).1, fun hh => hsub ((ha y).2 hh)⟩
  · intro k
    rw [borrow hinv (ha i).1 he, hd, Function.comp_apply, Equiv.swap_apply_right]

theorem scan (hL : ∀ i ∈ L, ∀ j ∈ M, i < j)
    (hbound : ∀ i, u i < b) (hleft : ∀ i ∈ L, 0 < u i)
    (hl : ∀ k, k + 1 < b → (L.filter (fun i => u i = k + 1)).card = stock b k)
    (h : SortedReach M u x r) :
    (∀ i, x i < b) ∧ ∃ z, LegalReach u z ∧ Agrees (seen L M r) (lower L x) z ∧
      ∀ k, (due (lower L x) z k).card = stock b k := by
  induction h with
  | refl =>
    refine ⟨hbound, u, .refl, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ L
      · exact ⟨by simp [lower, hi], fun _ => mem_seen.mpr (.inl hi)⟩
      simp [lower, hi]
    · intro k
      rw [lower_due hleft]
      by_cases hk : k + 1 < b
      · exact hl k hk
      have he : L.filter (fun i => u i = k + 1) = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro i hi
        exact hk ((mem_filter.mp hi).2 ▸ hbound i)
      rw [he, card_empty, stock]; omega
  | @step v i j r _ hr hi hj hij hinv ih =>
    obtain ⟨hb, y, hy, ha, hd⟩ := ih
    have hn (k) (hk : k ∈ M) : k ∉ L := fun hl' => lt_irrefl _ (hL _ hl' _ hk)
    have hvi : lower L v i = v i := if_neg (hn _ hi)
    have hvj : lower L v j = v j := if_neg (hn _ hj)
    obtain ⟨z, hz, ha', hd'⟩ := scan_step hL hi hj hij hr
      (by rw [hvj, hvi]; exact hinv) (by rw [hvi]; exact hb i) ha hd
    rw [lower_comp v (hn _ hi) (hn _ hj)]
    exact ⟨fun k => hb _, z, hy.trans hz, ha', hd'⟩

lemma Reach.outside (h : Reach M u x) (hi : i ∉ M) : x i = u i := by
  induction h with
  | refl => rfl
  | @step v p q _ hp hq _ _ ih =>
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (show i ≠ p from fun he => hi (he.symm ▸ hp)) (show i ≠ q from fun he => hi (he.symm ▸ hq)), ih]

/-- Fixed-buffer simulation of an arbitrary path of unrestricted improvements. -/
theorem simulate (hL : ∀ i ∈ L, ∀ j ∈ M, i < j)
    (hR : ∀ i ∈ L ∪ M, ∀ j ∈ R, i < j)
    (hbound : ∀ i, u i < b)
    (hleft : ∀ i ∈ L, 0 < u i) (hright : ∀ i ∈ R, u i + 1 < b)
    (hl : ∀ k, k + 1 < b → (L.filter (fun i => u i = k + 1)).card = b - (k + 1))
    (hr : ∀ k, k + 1 < b → (R.filter (fun i => u i = k)).card = b - (k + 1))
    (h : Reach M u x) : LegalReach u (raise R (lower L x)) := by
  obtain ⟨r, hsorted⟩ := h.sorted
  obtain ⟨_, z, hz, ha, hd⟩ := scan hL hbound hleft hl hsorted
  have hs : ∀ i ∈ seen L M r, ∀ j ∈ R, i < j := by
    intro i hi
    exact hR _ (mem_union.mpr ((mem_seen.mp hi).imp_right And.left))
  refine hz.trans (drain hs ha ?_)
  intro k
  have he : R.filter (fun i => lower L x i = k) = R.filter (fun i => u i = k) := by
    apply filter_congr
    intro i hi
    have hn : i ∉ L ∪ M := fun him => lt_irrefl _ (hR _ him _ hi)
    simp only [mem_union, not_or] at hn
    rw [lower, if_neg hn.1, h.outside hn.2]
  rw [he, hd, stock]
  by_cases hk : k + 1 < b
  · exact (hr k hk).symm
  have hem : R.filter (fun i => u i = k) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro i hi
    obtain ⟨hi', he'⟩ := mem_filter.mp hi
    exact hk (he' ▸ hright i hi')
  rw [hem, card_empty]
  omega

end JLL.Window
