import JLL.Basic

/-!
Uniform restricted permutations by successive interval shuffles.

For an increasing suffix of the positions, keep only those allowed permutations fixing
the prefix pointwise. Left multiplication by any permutation of the first available
interval preserves this set. Its fibres over the first position are therefore translates
of the corresponding set for the shorter suffix. Averaging removes the translations.
-/

open Finset
noncomputable section

namespace JLL

variable {n : ℕ}

namespace Shuffle

def slice (d : Fin n → Fin n) (l : List (Fin n)) : Finset (P n) :=
  (allowed d).filter (fun σ => ∀ k, k ∉ l → σ k = k)

variable {d : Fin n → Fin n} {i j r : Fin n} {g σ : P n} {l : List (Fin n)}

theorem mem_slice :
    σ ∈ slice d l ↔ (∀ k, σ k ≤ d k) ∧ (∀ k, k ∉ l → σ k = k) := by
  simp [slice, allowed]

theorem mem_block :
    g ∈ block i r ↔ ∀ k, k ∉ Icc i r → g k = k := by
  simp [block]

theorem block_card_ne (i r : Fin n) : ((block i r).card : ℝ) ≠ 0 := by
  have : (block i r).Nonempty := ⟨1, mem_block.mpr (by intros; rfl)⟩
  exact Nat.cast_ne_zero.mpr (card_pos.mpr this).ne'

theorem maps_interval (hg : g ∈ block i r) (hj : j ∈ Icc i r) : g j ∈ Icc i r := by
  by_contra h
  have heq : g j = j := g.injective (mem_block.mp hg (g j) h)
  rw [heq] at h
  exact h hj

theorem swap_mem (hj : j ∈ Icc i r) : Equiv.swap i j ∈ block i r := by
  have hi : i ∈ Icc i r := mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2⟩
  refine mem_block.mpr fun k hk => Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · rintro rfl
    contradiction
  · rintro rfl
    contradiction

theorem inv_mem (hg : g ∈ block i r) : g⁻¹ ∈ block i r := by
  refine mem_block.mpr fun k hk => g.injective ?_
  rw [Equiv.Perm.apply_inv_self, mem_block.mp hg k hk]

theorem mul_mem (hg : g ∈ block i r) (hσ : σ ∈ block i r) : g * σ ∈ block i r := by
  refine mem_block.mpr fun k hk => ?_
  rw [Equiv.Perm.mul_apply, mem_block.mp hσ k hk, mem_block.mp hg k hk]

theorem block_sum_mul (hg : g ∈ block i r) (F : P n → ℝ) :
    ∑ s ∈ block i r, F (s * g) = ∑ s ∈ block i r, F s := by
  refine sum_bij' (fun s _ => s * g) (fun s _ => s * g⁻¹)
    (fun _ hs => mul_mem hs hg) (fun _ hs => mul_mem hs (inv_mem hg)) ?_ ?_ (by intros; rfl)
  · intros
    simp
  · intros
    simp

theorem head_fixed (hi : i ∉ l) :
    σ ∈ slice d l ↔ σ ∈ slice d (i :: l) ∧ σ i = i := by
  simp only [mem_slice, List.mem_cons]
  constructor
  · rintro ⟨hσ, h⟩
    exact ⟨⟨hσ, fun k hk => h k fun h' => hk (.inr h')⟩, h i hi⟩
  · rintro ⟨⟨hσ, h⟩, hi'⟩
    refine ⟨hσ, fun k hk => ?_⟩
    by_cases hki : k = i
    · exact hki.symm ▸ hi'
    · exact h k (not_or.mpr ⟨hki, hk⟩)

theorem fixes_prefix (hs : ∀ k ∈ l, i < k) (hσ : σ ∈ slice d (i :: l))
    {k : Fin n} (hk : k < i) : σ k = k := by
  apply (mem_slice.mp hσ).2 k
  intro h
  rcases List.mem_cons.mp h with hki | hkl
  · exact hk.ne hki
  · exact not_le_of_gt (hs k hkl) hk.le

theorem head_mem (hs : ∀ k ∈ l, i < k) (hσ : σ ∈ slice d (i :: l)) :
    σ i ∈ Icc i (d i) := by
  refine mem_Icc.mpr ⟨le_of_not_gt fun h => ?_, (mem_slice.mp hσ).1 i⟩
  exact h.ne (σ.injective (fixes_prefix hs hσ h))

theorem mul_slice (hd : Monotone d) (hs : ∀ k ∈ l, i < k)
    (hu : ∀ k, i ≤ k → k ∈ i :: l) (hg : g ∈ block i (d i))
    (hσ : σ ∈ slice d (i :: l)) : g * σ ∈ slice d (i :: l) := by
  refine mem_slice.mpr ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases h : σ k ∈ Icc i (d i)
    · have hik : i ≤ k := by
        by_contra! hki
        rw [fixes_prefix hs hσ hki] at h
        exact not_le_of_gt hki (mem_Icc.mp h).1
      exact (mem_Icc.mp (maps_interval hg h)).2.trans (hd hik)
    · rw [mem_block.mp hg _ h]
      exact (mem_slice.mp hσ).1 k
  · rw [Equiv.Perm.mul_apply, (mem_slice.mp hσ).2 k hk]
    exact mem_block.mp hg k fun h => hk (hu k (mem_Icc.mp h).1)

theorem sum_mul_slice (hd : Monotone d) (hs : ∀ k ∈ l, i < k)
    (hu : ∀ k, i ≤ k → k ∈ i :: l) (hg : g ∈ block i (d i)) (F : P n → ℝ) :
    ∑ σ ∈ slice d (i :: l), F (g * σ) = ∑ σ ∈ slice d (i :: l), F σ := by
  refine sum_bij' (fun σ _ => g * σ) (fun σ _ => g⁻¹ * σ)
    (fun _ hσ => mul_slice hd hs hu hg hσ) (fun _ hσ => mul_slice hd hs hu (inv_mem hg) hσ)
    ?_ ?_ (by intros; rfl)
  · intros
    simp
  · intros
    simp

/-- Swap the chosen first entry with its index to reduce to a shorter suffix. -/
theorem fibre_sum (hd : Monotone d) (hs : ∀ k ∈ l, i < k)
    (hu : ∀ k, i ≤ k → k ∈ i :: l) (hj : j ∈ Icc i (d i)) (F : P n → ℝ) :
    ∑ σ ∈ (slice d (i :: l)).filter (fun σ => σ i = j), F σ =
      ∑ τ ∈ slice d l, F (Equiv.swap i j * τ) := by
  have hi : i ∉ l := fun h => lt_irrefl i (hs i h)
  refine Eq.symm (sum_bij' (fun τ _ => Equiv.swap i j * τ)
    (fun σ _ => Equiv.swap i j * σ) ?_ ?_ ?_ ?_ (by intros; rfl))
  · intro τ hτ
    obtain ⟨hτ', hτi⟩ := (head_fixed hi).mp hτ
    refine mem_filter.mpr ⟨mul_slice hd hs hu (swap_mem hj) hτ', ?_⟩
    rw [Equiv.Perm.mul_apply, hτi, Equiv.swap_apply_left]
  · intro σ hσ
    obtain ⟨hσ', hσi⟩ := mem_filter.mp hσ
    refine (head_fixed hi).mpr ⟨mul_slice hd hs hu (swap_mem hj) hσ', ?_⟩
    rw [Equiv.Perm.mul_apply, hσi, Equiv.swap_apply_right]
  · intros
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intros
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Count the same double sum using left invariance of the whole slice and right
invariance of the shuffle measure on each individual fibre. -/
theorem recursion (hd : Monotone d) (hs : ∀ k ∈ l, i < k)
    (hu : ∀ k, i ≤ k → k ∈ i :: l) (F : P n → ℝ) :
    ((block i (d i)).card : ℝ) * (∑ σ ∈ slice d (i :: l), F σ) =
      ((Icc i (d i)).card : ℝ) *
        ∑ g ∈ block i (d i), ∑ τ ∈ slice d l, F (g * τ) := by
  calc
    _ = ∑ g ∈ block i (d i), ∑ σ ∈ slice d (i :: l), F (g * σ) := by
      simp_rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun _ hg => (sum_mul_slice hd hs hu hg F).symm
    _ = ∑ g ∈ block i (d i), ∑ j ∈ Icc i (d i), ∑ τ ∈ slice d l,
        F (g * (Equiv.swap i j * τ)) := by
      refine sum_congr rfl fun g _ => ?_
      rw [← sum_fiberwise_of_maps_to (g := fun σ : P n => σ i) (t := Icc i (d i))
        (fun σ hσ => head_mem hs hσ)]
      exact sum_congr rfl fun j hj => fibre_sum hd hs hu hj (fun σ => F (g * σ))
    _ = ∑ _j ∈ Icc i (d i), ∑ g ∈ block i (d i), ∑ τ ∈ slice d l, F (g * τ) := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      simp only [← mul_assoc]
      exact block_sum_mul (swap_mem hj) (fun g => ∑ τ ∈ slice d l, F (g * τ))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem slice_nil (hle : ∀ k, k ≤ d k) : slice d [] = {1} := by
  ext σ
  rw [mem_slice, mem_singleton]
  constructor
  · intro h
    apply Equiv.ext
    intro k
    exact h.2 k (by simp)
  · rintro rfl
    exact ⟨hle, fun _ _ => rfl⟩

theorem sum_suffix (d : Fin n → Fin n) (hd : Monotone d) (hle : ∀ k, k ≤ d k)
    (f : P n → ℝ) (l : List (Fin n)) (hs : l.Pairwise (· < ·))
    (hu : ∀ j ∈ l, ∀ k, j ≤ k → k ∈ l) (x : P n) :
    ∑ σ ∈ slice d l, f (x * σ) =
      (∏ i ∈ l.toFinset, ((d i).val + 1 - i.val : ℕ)) •
        (l.foldr (fun i g => avgI i (d i) g) f) x := by
  induction l generalizing x with
  | nil => simp [slice_nil hle]
  | cons i l ih =>
    obtain ⟨hs, hsl⟩ := List.pairwise_cons.mp hs
    have hi : i ∉ l.toFinset := by
      rw [List.mem_toFinset]
      exact fun h => lt_irrefl i (hs i h)
    have hu' : ∀ j ∈ l, ∀ k, j ≤ k → k ∈ l := by
      intro j hj k hjk
      rcases List.mem_cons.mp (hu j (List.mem_cons_of_mem _ hj) k hjk) with h | h
      · exact False.elim ((lt_of_lt_of_le (hs j hj) hjk).ne h.symm)
      · exact h
    rw [List.toFinset_cons, prod_insert hi, List.foldr_cons, avgI, nsmul_eq_mul,
      Nat.cast_mul, ← mul_div_assoc, eq_div_iff (block_card_ne i (d i)), mul_comm]
    have step := recursion hd hs (hu i List.mem_cons_self) (fun σ => f (x * σ))
    simp only [← mul_assoc, ih hsl hu', nsmul_eq_mul, Fin.card_Icc] at step
    rw [step, ← mul_sum, mul_assoc]

theorem fold_one (d : Fin n → Fin n) (l : List (Fin n)) :
    l.foldr (fun i g => avgI i (d i) g) (fun _ => 1) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    funext x
    simp [avgI, div_self (block_card_ne i (d i))]

end Shuffle

/-- The uniform distribution on the allowed permutations is generated by
independently shuffling the intervals [i,d i] in increasing order of i. -/
theorem shuffle_sum (d : Fin n → Fin n) (hd : Monotone d) (hle : ∀ i, i ≤ d i)
    (f : P n → ℝ) (x : P n) :
    ∑ σ ∈ allowed d, f (x * σ) =
      (∏ i, ((d i).val + 1 - i.val : ℕ)) •
        ((List.finRange n).foldr (fun i g => avgI i (d i) g) f) x := by
  have h := Shuffle.sum_suffix d hd hle f (List.finRange n) (List.pairwise_lt_finRange n)
    (fun _ _ k _ => List.mem_finRange k) x
  have ht : (List.finRange n).toFinset = univ := by ext; simp
  simpa [Shuffle.slice, ht] using h

/-- Exact number of allowed permutations. -/
theorem card_allowed (d : Fin n → Fin n) (hd : Monotone d) (hle : ∀ i, i ≤ d i) :
    (allowed d).card = ∏ i, ((d i).val + 1 - i.val : ℕ) := by
  have h := shuffle_sum d hd hle (fun _ => 1) 1
  rw [Shuffle.fold_one] at h
  apply Nat.cast_injective (R := ℝ)
  simpa using h

end JLL
