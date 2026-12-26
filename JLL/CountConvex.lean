import JLL.CountBase

/-!
# Submodularity of log multiplicity

For each deadline value, taking the pointwise meet and join preserves the sum of
the two fibre sizes. Neither new fibre can be larger than both old ones, since
increasing lists cannot cross in opposite directions at a fixed level.
-/
open Finset
noncomputable section
namespace JLL
variable {n : ℕ}

private theorem factorial_shift (x y t : ℕ) (h : x ≤ y) :
    (x + t).factorial * y.factorial ≤ x.factorial * (y + t).factorial := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.factorial_succ, Nat.factorial_succ, mul_assoc,
      mul_left_comm x.factorial]
    exact Nat.mul_le_mul (by omega) ih

private theorem factorial_transfer {a b x y : ℕ} (hs : x + y = a + b)
    (hx : x ≤ a) (hy : y ≤ a) :
    x.factorial * y.factorial ≤ a.factorial * b.factorial := by
  have h := factorial_shift b x (a - x) (by omega)
  rw [show b + (a - x) = y by omega, show x + (a - x) = a by omega, mul_comm, mul_comm b.factorial] at h
  exact h

private theorem fibre_sum_eq (d e : Fin n → Fin n) (j : Fin n) :
    (univ.filter (fun i => (d ⊓ e) i = j)).card + (univ.filter (fun i => (d ⊔ e) i = j)).card =
      (univ.filter (fun i => d i = j)).card + (univ.filter (fun i => e i = j)).card := by
  simp_rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (d i) (e i) with h | h
  · simp [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · simp [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]

private theorem fibre_subset {d e : Fin n → Fin n} (hd : Monotone d) (he : Monotone e)
    (j : Fin n) (f : Fin n → Fin n) (hf : f = d ⊓ e ∨ f = d ⊔ e) :
    (univ.filter (fun i => f i = j)).card ≤ (univ.filter (fun i => d i = j)).card ∨
    (univ.filter (fun i => f i = j)).card ≤ (univ.filter (fun i => e i = j)).card := by
  by_cases h : ∀ i, f i = j → d i = j
  · left
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩
  push_neg at h
  obtain ⟨i, hi, hdi⟩ := h
  right
  apply card_le_card
  intro k hk
  replace hk := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ k, ?_⟩
  rcases hf with rfl | rfl
  · replace hi := min_eq_iff.mp hi
    replace hk := min_eq_iff.mp hk
    rcases le_total i k with hik | hki
    · have := hd hik
      omega
    · have := he hki
      omega
  · replace hi := max_eq_iff.mp hi
    replace hk := max_eq_iff.mp hk
    rcases le_total i k with hik | hki
    · have := he hik
      omega
    · have := hd hki
      omega

theorem multiplicity_submodular {d e : Fin n → Fin n} (hd : Monotone d) (he : Monotone e) :
    multiplicity (d ⊓ e) * multiplicity (d ⊔ e) ≤ multiplicity d * multiplicity e := by
  unfold multiplicity
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
  have hs := fibre_sum_eq d e j
  have hx := fibre_subset hd he j (d ⊓ e) (.inl rfl)
  have hy := fibre_subset hd he j (d ⊔ e) (.inr rfl)
  norm_cast
  rcases le_total (univ.filter (fun i => e i = j)).card
      (univ.filter (fun i => d i = j)).card with h | h
  · exact factorial_transfer hs (by omega) (by omega)
  · rw [mul_comm (univ.filter (fun i => d i = j)).card.factorial]
    rw [add_comm (univ.filter (fun i => d i = j)).card] at hs
    exact factorial_transfer hs (by omega) (by omega)

end JLL
