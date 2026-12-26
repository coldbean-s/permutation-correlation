import JLL.CountBase
import JLL.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Sorting deadlines and sampling two permutations

For arbitrary signed weights, expand the product over the positions of a permutation.
Sorting the resulting list of deadlines introduces a factorial for each tie. The sorting
permutation and the reordered entries are then two independent choices from the same
finite set, conditional on the sorted list.
-/

open Finset
noncomputable section
namespace JLL
variable {n : ℕ}

/-- Reordering deadlines preserves every fibre size. -/
theorem multiplicity_perm (d : Fin n → Fin n) (σ : P n) :
    multiplicity (d ∘ σ) = multiplicity d := by
  apply prod_congr rfl
  intro j _
  have h : (univ.filter (fun i => (d ∘ σ) i = j)).card =
      (univ.filter (fun i => d i = j)).card :=
    card_equiv σ fun i => by simp
  rw [h]

/-- Every sorting permutation is obtained uniquely by composing a fixed one
on the left with a permutation preserving the original deadline list. -/
theorem card_sorters (d : Fin n → Fin n) :
    ((univ.filter (fun σ : P n => Monotone (d ∘ σ))).card : ℝ) = multiplicity d := by
  have he : {σ : P n // d ∘ σ = d} ≃ {σ : P n // Monotone (d ∘ σ)} := by
    refine Equiv.subtypeEquiv (Equiv.mulRight (Tuple.sort d)) fun σ => ?_
    rw [← Tuple.comp_sort_eq_comp_iff_monotone]
    change d ∘ σ = d ↔ (d ∘ σ) ∘ Tuple.sort d = d ∘ Tuple.sort d
    exact ((Tuple.sort d).surjective.injective_comp_right.eq_iff).symm
  rw [← Fintype.card_subtype, ← Fintype.card_congr he, DomMulAct.stabilizer_card]
  simp only [multiplicity, Nat.cast_prod, Fintype.card_subtype]

/-- Sum over all deadline lists by first choosing a sorted list and then undoing the sort.
Repeated entries are accounted for by dividing by the stabilizer size. -/
theorem sum_sort (g : (Fin n → Fin n) → ℝ) :
    ∑ d, g d = ∑ d ∈ univ.filter Monotone, ∑ σ : P n, g (d ∘ σ.symm) / multiplicity d := by
  calc
    ∑ d, g d = ∑ d : Fin n → Fin n, ∑ σ : P n,
        if Monotone (d ∘ σ) then g d / multiplicity (d ∘ σ) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      simp_rw [multiplicity_perm]
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_sorters,
        mul_div_cancel₀ _ (multiplicity_pos d).ne']
    _ = ∑ σ : P n, ∑ d ∈ univ.filter Monotone, g (d ∘ σ.symm) / multiplicity d := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_filter]
      refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin n))) _ _ fun d => ?_
      change _ = if Monotone (d ∘ σ) then g ((d ∘ σ) ∘ σ.symm) / multiplicity (d ∘ σ) else 0
      rw [show (d ∘ σ) ∘ σ.symm = d by ext i; simp]
    _ = _ := sum_comm


private theorem expand_deadlines (w : Fin n → ℝ) (π : P n) :
    (∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) =
      ∑ d : Fin n → Fin n, if ∀ i, max i (π i) ≤ d i then ∏ i, w (d i) else 0 := by
  simp_rw [sum_filter]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin n)]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : ∀ i, max i (π i) ≤ d i
  · simp [hd]
  · rw [if_neg hd]
    push_neg at hd
    obtain ⟨i, hi⟩ := hd
    exact prod_eq_zero (mem_univ i) (if_neg (not_le.mpr hi))

private theorem allowed_pair (d : Fin n → Fin n) (π σ : P n) :
    (∀ i, max i (π i) ≤ (d ∘ σ.symm) i) ↔ σ ∈ allowed d ∧ π * σ ∈ allowed d := by
  rw [← σ.forall_congr_right]
  simp [allowed, Equiv.Perm.mul_apply, max_le_iff, forall_and]

/-- For fixed final permutation, the two passes are related by left multiplication. -/
theorem two_pass_weight (w : Fin n → ℝ) (π : P n) :
    (∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) =
      ∑ d ∈ univ.filter Monotone, ∑ σ ∈ allowed d,
        if π * σ ∈ allowed d then (∏ i, w (d i)) / multiplicity d else 0 := by
  rw [expand_deadlines, sum_sort]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => unfold allowed; rw [sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  have hw : (∏ i, w ((d ∘ σ.symm) i)) = ∏ i, w (d i) := σ.symm.prod_comp (w ∘ d)
  simp only [hw, allowed_pair, ite_and, ite_div, zero_div, allowed, mem_filter, mem_univ, true_and]

/-- The full two-pass representation. No positivity hypothesis is needed for the identity. -/
theorem two_pass (w : Fin n → ℝ) (f : P n → ℝ) :
    ∑ π : P n, (∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) * f π =
      ∑ d ∈ univ.filter Monotone, ((∏ i, w (d i)) / multiplicity d) *
        ∑ σ ∈ allowed d, ∑ τ ∈ allowed d, f (τ * σ⁻¹) := by
  simp_rw [two_pass_weight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  conv_rhs => unfold allowed; rw [sum_filter]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  change _ = if ∀ i, (π * σ) i ≤ d i then _ * f (π * σ * σ⁻¹) else 0
  simp [ite_mul, allowed]

end JLL
