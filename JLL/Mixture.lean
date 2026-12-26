import JLL.Weight
import JLL.Count
import JLL.Shuffle
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Positive association for the two-pass mixture

Apply the four functions theorem on the full lattice of deadline lists. Since the
conditional means are antitone, their product is bounded by the conditional mean
of the product at the meet. This gives the unnormalised inequality in one step.
-/

open Finset
noncomputable section
namespace JLL
variable {n : ℕ} {w : Fin n → ℝ}

private theorem mix_sum (K : (Fin n → Fin n) → (P n → ℝ) → ℝ)
    (hid : ∀ (d : Fin n → Fin n), Monotone d → (∀ i, i ≤ d i) → ∀ f : P n → ℝ,
      (∑ σ ∈ allowed d, ∑ τ ∈ allowed d, f (τ * σ⁻¹)) = ((allowed d).card : ℝ)^2 * K d f)
    (f : P n → ℝ) :
    ∑ π : P n, (∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) * f π =
      ∑ d, mass w d * K d f := by
  rw [two_pass, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : Monotone d
  · by_cases hle : ∀ i, i ≤ d i
    · rw [if_pos hd, hid d hd hle, card_allowed d hd hle, Nat.cast_prod,
        mass, if_pos ⟨hd, hle⟩, mul_assoc]
    · simp [mass, hd, hle, allowed_empty hd hle]
  · simp [mass, hd]

private theorem mix_down (hw : ∀ i, 0 ≤ w i)
    (K : (Fin n → Fin n) → (P n → ℝ) → ℝ)
    (hpos : ∀ d f, 0 ≤ f → 0 ≤ K d f)
    (hcov : ∀ d f g, Down f → Down g → K d f * K d g ≤ K d (f*g))
    (hanti : ∀ f, Down f → Antitone (fun d => K d f))
    (f g : P n → ℝ) (hf : Down f) (hg : Down g) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) :
    (∑ d, mass w d * K d f) * (∑ d, mass w d * K d g) ≤
      (∑ d, mass w d) * (∑ d, mass w d * K d (f*g)) := by
  rw [mul_comm (∑ d, mass w d)]
  refine four_functions_theorem_univ
    (fun d => mass w d * K d f) (fun d => mass w d * K d g)
    (fun d => mass w d * K d (f*g)) (mass w)
    (fun d => mul_nonneg (mass_nonneg hw d) (hpos d f hf₀))
    (fun d => mul_nonneg (mass_nonneg hw d) (hpos d g hg₀))
    (fun d => mul_nonneg (mass_nonneg hw d) (hpos d (f*g) (mul_nonneg hf₀ hg₀)))
    (mass_nonneg hw) ?_
  intro d e
  have hk : K d f * K e g ≤ K (d ⊓ e) (f*g) :=
    (mul_le_mul (hanti f hf inf_le_left) (hanti g hg inf_le_right)
      (hpos _ g hg₀) (hpos _ f hf₀)).trans (hcov _ f g hf hg)
  rw [mul_mul_mul_comm, mul_right_comm (mass w (d ⊓ e))]
  exact mul_le_mul (mass_lsm hw d e) hk (mul_nonneg (hpos d f hf₀) (hpos e g hg₀))
    (mul_nonneg (mass_nonneg hw _) (mass_nonneg hw _))

private theorem down_ind {A : Set (P n)} (hA : Closed A) :
    Down (A.indicator (fun _ => (1 : ℝ))) := by
  intro σ i j hij hs
  by_cases h : σ ∈ A
  · simp [h, hA σ i j hij hs h]
  · simp [h, Set.indicator]
    split <;> norm_num

/-- Any conditional laws satisfying the two-pass identity, association and the
antitone comparison of conditional means yield association of the mixture. -/
theorem mix_assoc (hw : ∀ i, 0 ≤ w i)
    (K : (Fin n → Fin n) → (P n → ℝ) → ℝ)
    (hconst : ∀ d, K d (fun _ => 1) = 1)
    (hpos : ∀ d f, 0 ≤ f → 0 ≤ K d f)
    (hcov : ∀ d f g, Down f → Down g → K d f * K d g ≤ K d (f*g))
    (hanti : ∀ f, Down f → Antitone (fun d => K d f))
    (hid : ∀ (d : Fin n → Fin n), Monotone d → (∀ i, i ≤ d i) → ∀ f : P n → ℝ,
      (∑ σ ∈ allowed d, ∑ τ ∈ allowed d, f (τ * σ⁻¹)) = ((allowed d).card : ℝ)^2 * K d f) :
    PosAssoc (fun π : P n => ∏ i, ∑ j ∈ univ.filter (fun j => max i (π i) ≤ j), w j) := by
  intro A B hA hB
  let F : Set (P n) → P n → ℝ := fun S => S.indicator (fun _ => 1)
  have nn : ∀ S, 0 ≤ F S := fun S σ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h := mix_down hw K hpos hcov hanti (F A) (F B) (down_ind hA) (down_ind hB)
    (nn A) (nn B)
  have htotal := mix_sum (w := w) K hid (fun _ => 1)
  simp only [hconst, mul_one] at htotal
  rw [← mix_sum K hid, ← mix_sum K hid, ← htotal, ← mix_sum K hid] at h
  have hi : F A * F B = F (A ∩ B) := by
    funext σ
    by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [F, ha, hb]
  rw [hi] at h
  simpa only [F, Set.indicator, mul_ite, mul_one, mul_zero] using h

end JLL
