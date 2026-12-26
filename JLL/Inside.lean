import JLL.Locality
import JLL.BufferSpec

/-! Strong closures in one common fibre.
The ambient permutation is inverted so that interval shuffles act on values.
Averaging over this interval removes all dependence on its internal order. -/
namespace JLL.Window
open Finset
noncomputable section
variable {n : ℕ} {c : Fin n → ℕ} {x y : P n} {D : Finset (Fin n)}
  {l r : Fin n} {A B : Set (P n)}

def invInd (A : Set (P n)) (x : P n) : ℝ := oneA A x⁻¹

lemma inv_mean (A : Set (P n)) : mean (invInd A) = prob A := by
  unfold mean prob invInd
  exact congrArg (fun a : ℝ => a / Fintype.card (P n)) (Equiv.sum_comp (Equiv.inv _) (oneA A))

lemma avg_mean (l r : Fin n) (f : P n → ℝ) : mean (avgI l r f) = mean f := by
  rw [mean, mean, avgI_total]

lemma avg_eq (hA : Saturated c A) (he : ∀ i, i ∉ Icc l r → c (x i) = c (y i)) :
    avgI l r (invInd A) x = avgI l r (invInd A) y := by
  obtain ⟨s, hs, he'⟩ := rearrange he
  rw [← avgI_invariant (l := l) (r := r) (s := s) hs]
  unfold avgI
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have hw : word c (x*s*t)⁻¹ = word c (y*t)⁻¹ := by
    funext i
    simp only [word, inv_inv, Equiv.Perm.mul_apply, he']
  unfold invInd
  by_cases h : (y*t)⁻¹ ∈ A
  · rw [one_mem h, one_mem (hA _ _ hw.symm h)]
  rw [one_nmem h, one_nmem (fun h' => h (hA _ _ hw h'))]


def Common (c : Fin n → ℕ) (D : Finset (Fin n)) (A B : Set (P n)) : Prop :=
  ∀ σ ∈ A, ∀ τ ∈ B, ∀ i, i ∉ D → word c σ i = word c τ i

lemma avg_ge (hA : Saturated c A) (hc : Common c (Icc l r) A B) (hx : x⁻¹ ∈ B) :
    prob A ≤ avgI l r (invInd A) x := by
  have hnn (y : P n) : 0 ≤ avgI l r (invInd A) y :=
    div_nonneg (sum_nonneg (fun _ _ => one_nonneg A _)) (block_pos _ _).le
  rw [← inv_mean, ← avg_mean l r, ← mean_const (n := n) (avgI l r (invInd A) x)]
  apply mean_le
  intro y
  by_cases h : ∃ t ∈ block l r, (y*t)⁻¹ ∈ A
  · obtain ⟨t, ht, hmem⟩ := h
    rw [← avgI_invariant ht]
    exact (avg_eq hA (x := y*t) (y := x) fun i hi => by
      simpa only [word, inv_inv] using hc _ hmem _ hx i hi).le
  push_neg at h
  have h0 : avgI l r (invInd A) y = 0 := by
    unfold avgI invInd
    rw [sum_eq_zero (fun t ht => one_nmem (h t ht)), zero_div]
  rw [h0]
  exact hnn _

lemma inside_assoc (hA : Saturated c A) (hc : Common c (Icc l r) A B)
    (hf : DownOn l r (invInd A)) (hg : DownOn l r (invInd B)) :
    prob A * prob B ≤ prob (A ∩ B) := by
  have hp : invInd A * invInd B = invInd (A ∩ B) :=
    funext (fun x => one_inter A B x⁻¹)
  calc
    _ = mean (fun x => prob A * invInd B x) := by rw [mean_mul, inv_mean]
    _ ≤ mean (fun x => avgI l r (invInd A) x * invInd B x) := by
      apply mean_le
      intro x
      by_cases hx : x⁻¹ ∈ B
      · exact mul_le_mul_of_nonneg_right (avg_ge hA hc hx) (one_nonneg B _)
      simp only [invInd, one_nmem hx, mul_zero, le_refl]
    _ = mean (fun x => avgI l r (invInd A) x * avgI l r (invInd B) x) := by
      unfold mean
      rw [avgI_sq, avgI_adjoint]
    _ ≤ mean (avgI l r (invInd A * invInd B)) := mean_le (avgI_assoc_on l r hf hg)
    _ = _ := by rw [hp, avg_mean, inv_mean]


/-- Take all witnesses with prescribed exterior, allowing arbitrary improvements
in the middle. -/
def hull (c : Fin n → ℕ) (D : Finset (Fin n)) (p : Fin n → ℕ) (A : Set (P n)) :
    Set (P n) :=
  {σ | ∃ τ ∈ A, (∀ i, i ∉ D → word c τ i = p i) ∧ Reach D (word c τ) (word c σ)}

variable {p : Fin n → ℕ}

lemma hull_sat : Saturated c (hull c D p A) := by
  rintro σ τ he ⟨ρ, hr, hp, h⟩
  exact ⟨ρ, hr, hp, he ▸ h⟩

lemma hull_out {σ : P n} (h : σ ∈ hull c D p A) :
    ∀ i, i ∉ D → word c σ i = p i := by
  obtain ⟨τ, _, hp, hr⟩ := h
  suffices ∀ v, Reach D (word c τ) v → ∀ i, i ∉ D → v i = p i from this _ hr
  intro v hv
  induction hv with
  | refl => exact hp
  | @step v i j _ hi hj _ _ ih =>
    intro k hk
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; contradiction
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, ih k hk]


lemma hull_down (hc : Monotone c) : DownOn l r (invInd (hull c (Icc l r) p A)) := by
  intro σ i j hi hj hij hs
  unfold invInd
  by_cases h : σ⁻¹ ∈ hull c (Icc l r) p A
  · rw [one_mem h]
    apply le_of_eq
    symm
    apply one_mem
    obtain ⟨τ, ht, hp, hr⟩ := h
    refine ⟨τ, ht, hp, ?_⟩
    rw [mul_inv_rev, show (Equiv.swap i j)⁻¹ = Equiv.swap i j by simp, word_swap]
    have he : word c σ⁻¹ j ≤ word c σ⁻¹ i := by simpa [word] using hc hs.le
    rcases he.eq_or_lt with he|he
    · have hfix : word c σ⁻¹ ∘ Equiv.swap i j = word c σ⁻¹ := by
        funext k
        by_cases ha : k = i
        · simpa [ha] using he
        by_cases hb : k = j
        · simpa [hb] using he.symm
        simp [Equiv.swap_apply_of_ne_of_ne ha hb]
      rw [hfix]
      exact hr
    exact hr.step hi hj hij he
  rw [one_nmem h]
  exact one_nonneg _ _

theorem hull_assoc (hc : Monotone c) {h : ℕ} (hn : 2*h < n) :
    prob (hull c (core n h) p A) * prob (hull c (core n h) p B) ≤
    prob (hull c (core n h) p A ∩ hull c (core n h) p B) := by
  let l : Fin n := ⟨h, by omega⟩
  let r : Fin n := ⟨n-1-h, by omega⟩
  have he : core n h = Icc l r := by
    ext i
    simp [core, l, r, Fin.le_def]
    omega
  rw [he]
  exact inside_assoc hull_sat
    (fun _ ha _ hb i hi => (hull_out ha i hi).trans (hull_out hb i hi).symm)
    (hull_down hc) (hull_down hc)

end
end JLL.Window
