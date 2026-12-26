import JLL.Block
import JLL.Kernel

open Finset
noncomputable section
namespace JLL
variable {n : ℕ} {f g : P n → ℝ}

lemma Down.seq (hf : Down f) (d : Fin n → Fin n) (L : List (Fin n)) : Down (K d L f) := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact ih.avg i (d i)

theorem K_assoc (d : Fin n → Fin n) (L : List (Fin n)) (hf : Down f) (hg : Down g) (x : P n) :
    K d L f x * K d L g x ≤ K d L (f*g) x := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons i L ih =>
    have h : K d L f * K d L g ≤ K d L (f*g) := ih
    exact (avgI_assoc i (d i) (hf.seq d L) (hg.seq d L) x).trans (avgI_mono i (d i) h x)

theorem allowed_assoc_sum {d : Fin n → Fin n} (hd : Monotone d) (hle : ∀ i, i ≤ d i)
    {f g : P n → ℝ} (hf : Down f) (hg : Down g) :
    (∑ σ ∈ allowed d, f σ) * (∑ σ ∈ allowed d, g σ) ≤
    ((allowed d).card : ℝ) * ∑ σ ∈ allowed d, f σ * g σ := by
  have hs (h : P n → ℝ) : ∑ σ ∈ allowed d, h σ =
      ((allowed d).card : ℝ) * K d (List.finRange n) h 1 := by
    simpa only [one_mul, K, card_allowed d hd hle, nsmul_eq_mul] using shuffle_sum d hd hle h 1
  change _ ≤ _ * ∑ σ ∈ allowed d, (f*g) σ
  rw [hs, hs, hs, mul_mul_mul_comm, ← mul_assoc ((allowed d).card : ℝ) ((allowed d).card : ℝ)]
  exact mul_le_mul_of_nonneg_left (K_assoc d (List.finRange n) hf hg 1) (mul_self_nonneg _)

end JLL
