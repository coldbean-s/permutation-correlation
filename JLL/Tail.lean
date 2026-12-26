import JLL.Reverse
import JLL.Allowed
import JLL.Mixture

open Finset
noncomputable section
namespace JLL
variable {n : ℕ} {f g : P n → ℝ}

theorem K_nonneg (d : Fin n → Fin n) (L : List (Fin n)) (hf : 0 ≤ f) : 0 ≤ K d L f := by
  induction L with
  | nil => exact hf
  | cons i L ih =>
    have h := avgI_mono i (d i) ih
    rw [show (0 : P n → ℝ) = fun _ => 0 from rfl, avgI_const] at h
    exact h

theorem K_enlarge {d e : Fin n → Fin n} (h : d ≤ e) (L : List (Fin n))
    (hf : Down f) (hg : Down g) :
    ∑ x, f x * K e L g x ≤ ∑ x, f x * K d L g x := by
  induction L generalizing f with
  | nil => exact le_rfl
  | cons i L ih =>
    refine (avgI_enlarge (Icc_subset_Icc (le_refl i) (h i)) hf (hg.seq e L)).trans ?_
    change _ ≤ ∑ x, f x * avgI i (d i) (K d L g) x
    rw [avgI_adjoint, avgI_adjoint]
    exact ih (hf.avg i (d i))

theorem K_anti (L : List (Fin n)) (hf : Down f) :
    Antitone (fun d => K d L f 1) := by
  intro d e h
  let δ : P n → ℝ := fun x => if x = 1 then 1 else 0
  have hd : Down δ := by
    intro x i j hij hs
    have hx : x ≠ 1 := fun he => by subst x; exact (not_lt.mpr hij.le) hs
    simp only [δ, if_neg hx]
    split <;> norm_num
  simpa only [δ, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, if_true] using
    K_enlarge h L hd hf

theorem tail_assoc {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    PosAssoc (fun π : P n => ∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) := by
  exact mix_assoc hw passes
    (fun d => congrFun (Shuffle.fold_one d _) 1)
    (fun d f hf => K_nonneg d _ hf 1)
    (fun d f g hf hg => K_assoc d _ hf hg 1)
    (fun f hf => K_anti _ hf)
    passes_id

end JLL
