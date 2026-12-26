import JLL.Basic

open Finset
noncomputable section
namespace JLL

def cost (k : ℕ) : ℕ := if 1 < k then 1 else 0
def displacement {n : ℕ} (V : ℕ → ℕ) (q : ℝ) (σ : P n) : ℝ :=
  q ^ ∑ i, V ((i.val - (σ i).val + ((σ i).val - i.val)))

namespace Three
def A : Set (P 3) := {σ | σ 0 = 0}
def B : Set (P 3) := {σ | σ 2 = 2}

lemma a_closed : Closed A := by
  intro σ i j hij hs h
  change σ 0 = 0 at h
  have hi : (0 : Fin 3) ≠ i := by rintro rfl; rw [h] at hs; omega
  have hj : (0 : Fin 3) ≠ j := by omega
  change (σ * Equiv.swap i j) 0 = 0
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj, h]

lemma b_closed : Closed B := by
  intro σ i j hij hs h
  change σ 2 = 2 at h
  have hi : (2 : Fin 3) ≠ i := by omega
  have hj : (2 : Fin 3) ≠ j := by rintro rfl; rw [h] at hs; omega
  change (σ * Equiv.swap i j) 2 = 2
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj, h]

private abbrev u : P 3 := Equiv.swap 0 1
private abbrev v : P 3 := Equiv.swap 1 2
private abbrev z : P 3 := Equiv.swap 0 2

lemma all_six (f : P 3 → ℝ) :
    ∑ σ, f σ = f 1 + (f u + (f v + (f (u*v) + (f (v*u) + f z)))) := by
  have he : (univ : Finset (P 3)) = {1,u,v,u*v,v*u,z} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  rw [he]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

theorem negative : ¬ PosAssoc (displacement (n := 3) cost (1/4)) := by
  intro h
  have c := h A B a_closed b_closed
  simp only [all_six, Set.indicator, displacement, Fin.sum_univ_three] at c
  norm_num [Set.indicator, A, B, cost, u, v, z,
    Equiv.swap_apply_def, show (2:Fin 3) ≠ 1 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide, show (0:Fin 3) ≠ 2 by decide, show (2:Fin 3).val = 2 by rfl] at c

end Three

theorem counterexample :
    ∃ (V : ℕ → ℕ) (q : ℝ), Monotone V ∧ V 0 = 0 ∧ 0 < q ∧ q < 1 ∧
      ¬ PosAssoc (displacement (n := 3) V q) := by
  refine ⟨cost, 1/4, ?_, rfl, by norm_num, by norm_num, Three.negative⟩
  intro a b hab
  unfold cost
  split_ifs <;> omega
end JLL

namespace JLL

/-- A nondecreasing cost on all real distances, evaluated at unit-spaced points. -/
def stepCost (t : ℝ) : ℝ := if 1 < t then 1 else 0

theorem real_counterexample :
    Monotone stepCost ∧ stepCost 0 = 0 ∧ (∀ t, 0 ≤ stepCost t) ∧
    ¬ PosAssoc (fun σ : P 3 => (1/4 : ℝ) ^
      ∑ i, stepCost |(i.val : ℝ) - (σ i).val|) := by
  refine ⟨?_, by norm_num [stepCost], ?_, ?_⟩
  · intro a b h
    unfold stepCost
    split_ifs <;> linarith
  · intro t
    unfold stepCost
    split <;> norm_num
  have he (a b : ℕ) : stepCost |(a : ℝ) - b| = (cost (a-b+(b-a)) : ℝ) := by
    have hab : |(a : ℝ) - b| = ((a-b+(b-a) : ℕ) : ℝ) := by
      rcases le_total a b with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h,
          zero_add, Nat.cast_sub h, neg_sub]
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h,
          add_zero, Nat.cast_sub h]
    rw [hab]
    generalize a - b + (b - a) = d
    simp [stepCost, cost, apply_ite Nat.cast]
  simp only [he, ← Nat.cast_sum, Real.rpow_natCast]
  exact Three.negative

end JLL
