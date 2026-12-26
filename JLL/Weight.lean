import JLL.Basic
import JLL.CountConvex

/-!
# Weights on sorted deadline lists

The two numerator products are modular, and the factorial denominator is
log-submodular. Extending by zero outside the admissible lists preserves the
lattice inequality, even when some weights vanish.
-/
open Finset
noncomputable section
namespace JLL
variable {n : ℕ} {w : Fin n → ℝ}

/-- A deficient prefix cannot receive distinct labels within its deadlines. -/
theorem allowed_empty {d : Fin n → Fin n} (hd : Monotone d) (h : ¬ ∀ i, i ≤ d i) :
    allowed d = ∅ := by
  push_neg at h
  obtain ⟨i, hi⟩ := h
  ext σ
  simp only [Finset.not_mem_empty, iff_false]
  intro hσ
  have hσ' : ∀ j, σ j ≤ d j := (mem_filter.mp hσ).2
  have hc : (Iic i).card ≤ (Iic (d i)).card := calc
    _ = ((Iic i).image σ).card := (card_image_of_injective _ σ.injective).symm
    _ ≤ _ := card_le_card (image_subset_iff.mpr fun j hj =>
      mem_Iic.mpr ((hσ' j).trans (hd (mem_Iic.mp hj))))
  simp only [Fin.card_Iic] at hc
  omega

def mass (w : Fin n → ℝ) (d : Fin n → Fin n) : ℝ :=
  if Monotone d ∧ ∀ i, i ≤ d i then
    (∏ i, w (d i)) / multiplicity d * (∏ i, (((d i).val + 1 - i.val : ℕ) : ℝ)) ^ 2
  else 0

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (d : Fin n → Fin n) :
    0 ≤ mass w d := by
  unfold mass
  split
  · exact mul_nonneg (div_nonneg (prod_nonneg fun _ _ => hw _) (multiplicity_pos d).le)
      (sq_nonneg _)
  · exact le_rfl

private theorem prod_modular (g : Fin n → Fin n → ℝ) (d e : Fin n → Fin n) :
    (∏ i, g i (d i)) * (∏ i, g i (e i)) =
      (∏ i, g i ((d ⊓ e) i)) * (∏ i, g i ((d ⊔ e) i)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases le_total (d i) (e i) with h | h
  · simp [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · simp [inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm]

theorem mass_lsm (hw : ∀ i, 0 ≤ w i) (d e : Fin n → Fin n) :
    mass w d * mass w e ≤ mass w (d ⊓ e) * mass w (d ⊔ e) := by
  have hnn := mul_nonneg (mass_nonneg hw (d ⊓ e)) (mass_nonneg hw (d ⊔ e))
  by_cases hd : Monotone d ∧ ∀ i, i ≤ d i
  case neg => rwa [show mass w d = 0 by simp [mass, hd], zero_mul]
  by_cases he : Monotone e ∧ ∀ i, i ≤ e i
  case neg => rwa [show mass w e = 0 by simp [mass, he], mul_zero]
  have hi : Monotone (d ⊓ e) ∧ ∀ i, i ≤ (d ⊓ e) i :=
    ⟨hd.1.inf he.1, fun i => le_inf (hd.2 i) (he.2 i)⟩
  have hs : Monotone (d ⊔ e) ∧ ∀ i, i ≤ (d ⊔ e) i :=
    ⟨hd.1.sup he.1, fun i => le_sup_of_le_left (hd.2 i)⟩
  simp only [mass, if_pos hd, if_pos he, if_pos hi, if_pos hs]
  conv_lhs => rw [mul_mul_mul_comm, div_mul_div_comm, ← mul_pow]
  conv_rhs => rw [mul_mul_mul_comm, div_mul_div_comm, ← mul_pow]
  rw [prod_modular (fun _ => w) d e,
    prod_modular (fun i j : Fin n => ((j.val + 1 - i.val : ℕ) : ℝ)) d e]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left
      (mul_nonneg (prod_nonneg fun _ _ => hw _) (prod_nonneg fun _ _ => hw _))
      (mul_pos (multiplicity_pos _) (multiplicity_pos _))
      (multiplicity_submodular hd.1 he.1))
    (sq_nonneg _)

end JLL
