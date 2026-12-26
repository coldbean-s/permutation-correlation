import JLL.Kernel
import JLL.Shuffle

/-!
Each interval shuffle is self-adjoint for counting measure. Reversing a list
therefore gives the adjoint of the full operator. This identifies the output
of the backward pass with the inverse of a uniform allowed permutation.
-/
open Finset
noncomputable section
namespace JLL
variable {n : ℕ}

theorem K_adjoint (d : Fin n → Fin n) (L : List (Fin n)) (h f : P n → ℝ) :
    ∑ y, K d L h y * f y = ∑ x, h x * K d L.reverse f x := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih =>
    change (∑ y, avgI i (d i) (K d L h) y * f y) = _
    rw [← avgI_adjoint, ih]
    simp [K, List.foldr_append]

theorem reverse_sum (d : Fin n → Fin n) (hd : Monotone d) (hle : ∀ i, i ≤ d i)
    (f : P n → ℝ) (x : P n) :
    ∑ σ ∈ allowed d, f (x * σ⁻¹) =
      ((allowed d).card : ℝ) * K d (List.finRange n).reverse f x := by
  let δ : P n → ℝ := fun y => if y = x then 1 else 0
  calc
    _ = ∑ σ ∈ allowed d, ∑ y, δ (y * σ) * f y := by
      refine sum_congr rfl fun σ _ => ?_
      simp [δ, ← eq_mul_inv_iff_mul_eq, ite_mul]
    _ = ∑ y, (∑ σ ∈ allowed d, δ (y * σ)) * f y := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = ((allowed d).card : ℝ) * ∑ y, K d (List.finRange n) δ y * f y := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [shuffle_sum d hd hle, ← card_allowed d hd hle, nsmul_eq_mul, mul_assoc]
      rfl
    _ = _ := by
      rw [K_adjoint]
      simp [δ, ite_mul]

/-- Summing over two independently chosen allowed permutations agrees with the
forward and backward passes, up to the total number of ordered pairs. -/
theorem passes_id (d : Fin n → Fin n) (hd : Monotone d) (hle : ∀ i, i ≤ d i)
    (f : P n → ℝ) :
    (∑ σ ∈ allowed d, ∑ τ ∈ allowed d, f (τ * σ⁻¹)) =
      ((allowed d).card : ℝ) ^ 2 * passes d f := by
  rw [sum_comm]
  simp_rw [reverse_sum d hd hle]
  have h := shuffle_sum d hd hle (K d (List.finRange n).reverse f) 1
  simp only [one_mul, ← card_allowed d hd hle, nsmul_eq_mul] at h
  rw [← mul_sum, h, sq, mul_assoc]
  simp [passes, K, List.foldr_append]

end JLL
