import JLL.Tail
import Mathlib.Data.Nat.Dist

/-!
Positive association for the footrule distance (Question 1), a single cut
(Question 2), and products of crossing penalties on any finite collection of cuts.
-/

open Finset
noncomputable section
namespace JLL

variable {n : ℕ}

namespace Penalty

/-- A positive factor independent of the permutation cancels in the association inequality. -/
theorem cancel {c : ℝ} (hc : 0 < c) {f g : P n → ℝ}
    (he : ∀ π, g π = c * f π) (hg : PosAssoc g) : PosAssoc f := by
  intro A B hA hB
  have h := hg A B hA hB
  rw [show g = fun π => c * f π from funext he] at h
  simp only [Set.indicator_const_mul, ← mul_sum] at h
  rw [mul_mul_mul_comm c _ c, mul_mul_mul_comm c (∑ σ, f σ) c] at h
  exact le_of_mul_le_mul_left h (mul_pos hc hc)

/-- Realize a nonnegative antitone sequence as the tails of its discrete differences. -/
theorem tails {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : Antitone v) :
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ i, (∑ j ∈ univ.filter (fun j => i ≤ j), w j) = v i := by
  let u : ℕ → ℝ := fun k => if h : k < n then v ⟨k, h⟩ else 0
  have hu (i : Fin n) : u i.val = v i := by simp [u, i.isLt]
  refine ⟨fun j => u j.val - u (j.val + 1), fun j => ?_, fun i => ?_⟩
  · simp only [hu, sub_nonneg]
    unfold u
    split
    · exact hv' (show j ≤ ⟨j.val + 1, by assumption⟩ from Nat.le_succ j.val)
    · exact hv j
  · calc
      _ = ∑ k ∈ Ico i.val n, (u k - u (k + 1)) := by
        refine sum_bij' (fun j _ => j.val) (fun k hk => ⟨k, (mem_Ico.mp hk).2⟩)
          (fun j hj => mem_Ico.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩)
          (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hk).1⟩)
          (by intros; rfl) (by intros; rfl) (by intros; rfl)
      _ = v i := by
        rw [sum_Ico_eq_sub _ i.isLt.le, sum_range_sub', sum_range_sub', hu,
          show u n = 0 by simp [u]]
        ring

theorem max_assoc {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : Antitone v) :
    PosAssoc (fun π : P n => ∏ i, v (max i (π i))) := by
  obtain ⟨w, hw, h⟩ := tails hv hv'
  simpa only [h] using tail_assoc hw

theorem twice_max (π : P n) :
    ∑ i, 2 * (max i (π i)).val =
      2 * (∑ i : Fin n, i.val) + ∑ i, Nat.dist i.val (π i).val := by
  calc
    _ = ∑ i, (i.val + (π i).val + Nat.dist i.val (π i).val) := by
      refine sum_congr rfl fun i _ => ?_
      unfold Nat.dist
      rcases le_total i (π i) with h | h
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left h]
        omega
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp π Fin.val, two_mul]

end Penalty

/-- Question 1. The exponent is the total absolute displacement. -/
theorem question1 {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    PosAssoc (fun π : P n => q ^ ∑ i, Nat.dist i.val (π i).val) := by
  let v : Fin n → ℝ := fun i => q ^ (2 * i.val)
  have hv : ∀ i, 0 ≤ v i := fun i => (pow_pos hq _).le
  have hv' : Antitone v := fun _ _ hij =>
    pow_le_pow_of_le_one hq.le hu (Nat.mul_le_mul_left _ hij)
  refine Penalty.cancel (pow_pos hq (2 * ∑ i : Fin n, i.val)) ?_
    (Penalty.max_assoc hv hv')
  intro π
  unfold v
  rw [prod_pow_eq_pow_sum, Penalty.twice_max, pow_add]

namespace Penalty

/-- Cumulative penalty up to a position. A cut k separates indices less than k
from indices greater than or equal to k. -/
def cumulative (S : Finset ℕ) (r : ℕ → ℝ) (i : Fin n) : ℝ :=
  ∏ k ∈ S, if k ≤ i.val then r k else 1

theorem cross (S : Finset ℕ) (r : ℕ → ℝ) (i j : Fin n) :
    cumulative S r (max i j) = cumulative S r i *
      ∏ k ∈ S, if i.val < k ∧ k ≤ j.val then r k else 1 := by
  unfold cumulative
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    split_ifs <;> first | omega | simp
  · rw [max_eq_left hij]
    split_ifs <;> first | omega | simp

theorem cross_product (S : Finset ℕ) (r : ℕ → ℝ) (π : P n) :
    (∏ i, cumulative S r (max i (π i))) =
      (∏ i : Fin n, cumulative S r i) *
      ∏ k ∈ S, r k ^ (univ.filter (fun i => i.val < k ∧ k ≤ (π i).val)).card := by
  simp_rw [cross S r]
  rw [prod_mul_distrib, prod_comm (s := univ) (t := S)]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [← prod_filter, prod_const]

end Penalty

/-- Products of positive crossing penalties for any finite set of cuts. -/
theorem cut_assoc_pos (S : Finset ℕ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ S, 0 < r k) (hu : ∀ k ∈ S, r k ≤ 1) :
    PosAssoc (fun π : P n =>
      ∏ k ∈ S, r k ^ (univ.filter (fun i => i.val < k ∧ k ≤ (π i).val)).card) := by
  have hv : ∀ i : Fin n, 0 < Penalty.cumulative S r i := by
    intro i
    refine prod_pos fun k hk => ?_
    split
    · exact hr k hk
    · exact one_pos
  have hv' : Antitone (Penalty.cumulative S r (n := n)) := by
    intro i j hij
    refine prod_le_prod (fun k hk => ?_) (fun k hk => ?_)
    · split
      · exact (hr k hk).le
      · exact zero_le_one
    · split_ifs <;> first | exact le_rfl | exact hu k hk | omega
  exact Penalty.cancel (prod_pos (fun i _ => hv i)) (Penalty.cross_product S r)
    (Penalty.max_assoc (fun i => (hv i).le) hv')

/-- Question 2. Only crossings of the middle cut contribute to the exponent. -/
theorem question2 {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    PosAssoc (fun π : P n =>
      q ^ (univ.filter (fun i => i.val < n / 2 ∧ n / 2 ≤ (π i).val)).card) := by
  simpa only [prod_singleton] using
    cut_assoc_pos (n := n) {n / 2} (r := fun _ => q)
      (fun _ _ => hq) (fun _ _ => hu)

open Filter Topology

/-- On a finite space the four sums in the association inequality vary continuously
under a continuous deformation of the weights. -/
theorem Penalty.at_zero {f : ℝ → P n → ℝ} (hf : ∀ π, Continuous (fun t => f t π))
    (h : ∀ t, 0 < t → t ≤ 1 → PosAssoc (f t)) : PosAssoc (f 0) := by
  intro A B hA hB
  have hc (C : Set (P n)) : Continuous (fun t => ∑ π, C.indicator (f t) π) := by
    apply continuous_finset_sum
    intro π _
    by_cases hp : π ∈ C
    · simpa [hp] using hf π
    · simp [hp]
      exact continuous_const
  have ht : Continuous (fun t => ∑ π, f t π) := continuous_finset_sum _ (fun π _ => hf π)
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    ((hc A).mul (hc B)).continuousWithinAt (ht.mul (hc (A ∩ B))).continuousWithinAt
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact h t ht.1 ht.2 A B hA hB

/-- The cut theorem also permits hard constraints. With the usual power convention,
zero weight at a cut excludes precisely the permutations crossing that cut. -/
theorem cut_assoc (S : Finset ℕ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ S, 0 ≤ r k) (hu : ∀ k ∈ S, r k ≤ 1) :
    PosAssoc (fun π : P n =>
      ∏ k ∈ S, r k ^ (univ.filter (fun i => i.val < k ∧ k ≤ (π i).val)).card) := by
  let f := fun (t : ℝ) (π : P n) =>
    ∏ k ∈ S, max (r k) t ^ (univ.filter (fun i => i.val < k ∧ k ≤ (π i).val)).card
  have he : (fun π : P n =>
      ∏ k ∈ S, r k ^ (univ.filter (fun i => i.val < k ∧ k ≤ (π i).val)).card) = f 0 := by
    funext π
    refine prod_congr rfl fun k hk => ?_
    rw [max_eq_left (hr k hk)]
  rw [he]
  refine Penalty.at_zero (fun π => ?_) (fun t ht ht' => ?_)
  · unfold f
    fun_prop
  · exact cut_assoc_pos S (r := fun k => max (r k) t)
      (fun _ _ => lt_of_lt_of_le ht (le_max_right _ _))
      (fun k hk => max_le (hu k hk) ht')

end JLL
