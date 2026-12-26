import JLL.WindowLegal

/-!
# Ordering unrestricted improvements by their right endpoints

A swap can be inserted into a sequence with nondecreasing right endpoints by
passing it back through the final swaps, changing their left endpoints when
necessary. When two pairs overlap, the three-letter relation may instead put
both right endpoints at the higher position.
-/

namespace JLL.Window
variable {n : ℕ}

/-- The reflexive transitive closure of unrestricted improvements on words. -/
inductive Reach (s : Finset (Fin n)) (u : Fin n → ℕ) : (Fin n → ℕ) → Prop
  | refl : Reach s u u
  | step {v : Fin n → ℕ} {i j : Fin n} (h : Reach s u v) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) (hw : v j < v i) :
      Reach s u (v ∘ Equiv.swap i j)

/-- A path of unrestricted improvements with nondecreasing right endpoints.
The final index is the last right endpoint, or zero for the empty path. -/
inductive SortedReach (s : Finset (Fin n)) (u : Fin n → ℕ) : (Fin n → ℕ) → ℕ → Prop
  | refl : SortedReach s u u 0
  | step {v : Fin n → ℕ} {i j : Fin n} {r : ℕ} (h : SortedReach s u v r) (hr : r ≤ j.val)
      (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) (hw : v j < v i) :
      SortedReach s u (v ∘ Equiv.swap i j) j.val


variable {s : Finset (Fin n)} {u v : Fin n → ℕ} {r : ℕ}

private lemma exchange_order (v : Fin n → ℕ) (i j p k : Fin n) :
    (v ∘ Equiv.swap i j) ∘ Equiv.swap p k =
      (v ∘ Equiv.swap p k) ∘ Equiv.swap (Equiv.swap p k i) (Equiv.swap p k j) := by
  change v ∘ ((Equiv.swap i j * Equiv.swap p k : P n) : Fin n → Fin n) =
    v ∘ ((Equiv.swap p k * Equiv.swap (Equiv.swap p k i) (Equiv.swap p k j) : P n) : Fin n → Fin n)
  rw [Equiv.swap_mul_eq_mul_swap, Equiv.swap_inv]

private lemma absorb_exchange (v : Fin n → ℕ) {p k j : Fin n} (hpk : p < k) (hkj : k < j) :
    (v ∘ Equiv.swap k j) ∘ Equiv.swap p k =
      (v ∘ Equiv.swap p j) ∘ Equiv.swap k j := by
  change v ∘ ((Equiv.swap k j * Equiv.swap p k : P n) : Fin n → Fin n) =
    v ∘ ((Equiv.swap p j * Equiv.swap k j : P n) : Fin n → Fin n)
  rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne hpk.ne (hpk.trans hkj).ne,
    Equiv.swap_apply_left]

private lemma same_exchange (v : Fin n → ℕ) {i j : Fin n} (hv : v i = v j) :
    v ∘ Equiv.swap i j = v := by
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with hi hj
  · exact hv.symm.trans (congrArg v hi.symm)
  · exact hv.trans (congrArg v hj.symm)
  · rfl

/-- Insert one improvement without exceeding the largest right endpoint seen so far. -/
lemma SortedReach.insert (h : SortedReach s u v r) {p k : Fin n}
    (hp : p ∈ s) (hk : k ∈ s) (hpk : p < k) (hw : v k < v p) :
    ∃ r' ≤ max r k.val, SortedReach s u (v ∘ Equiv.swap p k) r' := by
  induction h with
  | refl => exact ⟨_, le_max_right _ _, SortedReach.refl.step (Nat.zero_le _) hp hk hpk hw⟩
  | @step v i j r h hr hi hj hij hv ih =>
    by_cases hkj : j ≤ k
    · exact ⟨_, le_max_right _ _, (h.step hr hi hj hij hv).step hkj hp hk hpk hw⟩
    have hkj : k < j := lt_of_not_ge hkj
    have hjp := (hpk.trans hkj).ne'
    have hjk := hkj.ne'
    refine ⟨j.val, le_max_left _ _, ?_⟩
    by_cases hbefore : v k < v p
    · obtain ⟨r', hr', hs⟩ := ih hbefore
      rw [exchange_order, Equiv.swap_apply_of_ne_of_ne hjp hjk]
      have hset : Equiv.swap p k i ∈ s := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> assumption
      have hlt : Equiv.swap p k i < j := by
        rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      apply hs.step (hr'.trans (max_le hr hkj.le)) hset hj hlt
      rw [Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hjp hjk, Equiv.swap_apply_self]
      exact hv
    have hie : i = k := by
      by_contra hne
      rw [Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hjk.symm] at hw
      by_cases hpi : p = i
      · subst i
        rw [Equiv.swap_apply_left] at hw
        exact hbefore (hw.trans hv)
      · rw [Equiv.swap_apply_of_ne_of_ne hpi hjp.symm] at hw
        exact hbefore hw
    subst i
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hpk.ne hjp.symm] at hw
    rw [absorb_exchange v hpk hkj]
    have hs := h.step hr hp hj (hpk.trans hkj) hw
    have hle : (v ∘ Equiv.swap p j) j ≤ (v ∘ Equiv.swap p j) k := by
      rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hpk.ne' hjk.symm]
      exact le_of_not_gt hbefore
    rcases hle.eq_or_lt with he | ht
    · rwa [same_exchange _ he.symm]
    · exact hs.step le_rfl hk hj hkj ht

theorem Reach.sorted (h : Reach s u v) : ∃ r, SortedReach s u v r := by
  induction h with
  | refl => exact ⟨_, .refl⟩
  | step _ hi hj hij hw ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', _, hs⟩ := hr.insert hi hj hij hw
    exact ⟨r', hs⟩

end JLL.Window
