import JLL.WindowReduce

/-! For bounded word lengths the common sorted permutation gives a uniform atom. -/

namespace JLL.Window
open Finset
variable {n b : ℕ} {c : Fin n → ℕ}

private lemma adjacent_colours (hc : Balanced b c) (i j : Fin n)
    (hij : i < j) (hd : j.val ≤ i.val + 1) :
    c i = c j ∨ c j = c i + 1 := by
  have hcij := hc.1 hij.le
  by_contra h
  have hgap : c i + 1 < c j := by omega
  have hn := hc.2.2 (c i + 1) (hgap.trans (hc.2.1 j))
  have hp : 0 < (univ.filter (fun k => c k = c i + 1)).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hn
    omega
  obtain ⟨k, hk⟩ := card_pos.mp hp
  have hk' := (mem_filter.mp hk).2
  by_cases hki : k ≤ i
  · have := hc.1 hki
    omega
  · have := hc.1 (show j ≤ k by omega)
    omega

private lemma adjacent_window (hc : Balanced b c) {A : Set (P n)}
    (hA : LegalClosed c A) : WindowClosed 1 A := by
  intro σ i j hij hd hs ha
  rcases adjacent_colours hc i j hij hd with h | h
  · exact hA.1 σ _ (word_mul σ (stab_swap h)).symm ha
  · rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_comm]
    exact hA.2 σ _ _ hs (by simpa only [word, Equiv.Perm.inv_apply_self] using h) ha

lemma small (n N b : ℕ) (hn : n ≤ N) (c : Fin n → ℕ) (hc : Balanced b c)
    (δ : ℝ) (hδ : 0 < δ) : IntersectBound (LegalClosed c) δ (1 / (N.factorial : ℝ)) := by
  intro A B hA hB ha hb
  exact atom_bound hn
    ⟨mem_identity one_pos (adjacent_window hc hA) (hδ.trans_le ha),
     mem_identity one_pos (adjacent_window hc hB) (hδ.trans_le hb)⟩

end JLL.Window
