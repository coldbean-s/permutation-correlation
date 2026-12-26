import JLL.Basic

/-!
## Contiguous position blocks and their colour words

A word is represented by any permutation inducing it. Averaging over this
representation automatically gives the uniform law at fixed multiplicities.
-/

namespace JLL.Window
open Finset
noncomputable section

variable {n : ℕ}

/-- A distance bound on the positions of the transposition. -/
def WindowClosed (t : ℕ) (A : Set (P n)) : Prop :=
  ∀ σ : P n, ∀ i j : Fin n, i < j → j.val ≤ i.val + t →
    σ j < σ i → σ ∈ A → σ * Equiv.swap i j ∈ A

/-- An inversion in equal or consecutive position blocks can be sorted. -/
def NearClosed (c : Fin n → ℕ) (A : Set (P n)) : Prop :=
  ∀ σ : P n, ∀ i j : Fin n, i < j → c j ≤ c i + 1 →
    σ j < σ i → σ ∈ A → σ * Equiv.swap i j ∈ A

def word (c : Fin n → ℕ) (σ : P n) (i : Fin n) := c (σ⁻¹ i)

/-- An event on colour words closed under legal exchanges. -/
def LegalClosed (c : Fin n → ℕ) (A : Set (P n)) : Prop :=
  (∀ σ τ, word c σ = word c τ → σ ∈ A → τ ∈ A) ∧
  (∀ σ : P n, ∀ i j : Fin n, i < j → word c σ i = word c σ j + 1 →
    σ ∈ A → Equiv.swap i j * σ ∈ A)

def oneA (A : Set (P n)) : P n → ℝ := A.indicator (fun _ => 1)

def mean (f : P n → ℝ) : ℝ := (∑ σ, f σ) / Fintype.card (P n)

def prob (A : Set (P n)) : ℝ := mean (oneA A)

def stabilizer (c : Fin n → ℕ) := univ.filter (fun g : P n => ∀ i, c (g i) = c i)

def score (c : Fin n → ℕ) (A : Set (P n)) (σ : P n) : ℝ :=
  (∑ g ∈ stabilizer c, oneA A (σ * g)) / (stabilizer c).card

variable {c : Fin n → ℕ} {σ τ g s : P n} {A B : Set (P n)} {i j : Fin n}

lemma one_mem (h : σ ∈ A) : oneA A σ = 1 := Set.indicator_of_mem h _
lemma one_nmem (h : σ ∉ A) : oneA A σ = 0 := Set.indicator_of_not_mem h _
lemma one_nonneg (A : Set (P n)) (σ : P n) : 0 ≤ oneA A σ := by
  by_cases h : σ ∈ A
  · rw [one_mem h]; norm_num
  · rw [one_nmem h]

lemma mean_le {f h : P n → ℝ} (hle : ∀ σ, f σ ≤ h σ) : mean f ≤ mean h :=
  div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hle σ)) (by positivity)

lemma mean_const (r : ℝ) : mean (fun _ : P n => r) = r := by
  have h : (Fintype.card (P n) : ℝ) ≠ 0 := by positivity
  simp [mean, mul_div_cancel_left₀ _ h]

lemma mean_add (f h : P n → ℝ) : mean (fun σ => f σ + h σ) = mean f + mean h := by
  simp only [mean, sum_add_distrib, add_div]

lemma mean_mul (r : ℝ) (f : P n → ℝ) : mean (fun σ => r * f σ) = r * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

lemma prob_nonneg (A : Set (P n)) : 0 ≤ prob A := by
  rw [← mean_const (n := n) 0]
  exact mean_le (one_nonneg A)

lemma mem_stab : g ∈ stabilizer c ↔ ∀ i, c (g i) = c i := by simp [stabilizer]

lemma stab_nonempty (c : Fin n → ℕ) : (stabilizer c).Nonempty :=
  ⟨1, mem_stab.mpr (fun _ => rfl)⟩

lemma stab_pos (c : Fin n → ℕ) : 0 < ((stabilizer c).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (stab_nonempty c))

lemma stab_mul (hg : g ∈ stabilizer c) (hs : s ∈ stabilizer c) : g * s ∈ stabilizer c :=
  mem_stab.mpr (fun i => (mem_stab.mp hg (s i)).trans (mem_stab.mp hs i))

lemma stab_inv (hg : g ∈ stabilizer c) : g⁻¹ ∈ stabilizer c := by
  apply mem_stab.mpr
  intro i
  rw [← mem_stab.mp hg (g⁻¹ i), Equiv.Perm.apply_inv_self]

lemma stab_swap (hij : c i = c j) : Equiv.swap i j ∈ stabilizer c := by
  apply mem_stab.mpr
  intro k
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left, hij]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, hij]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma word_mul (σ : P n) (hg : g ∈ stabilizer c) : word c (σ * g) = word c σ := by
  ext i
  simp only [word, mul_inv_rev, Equiv.Perm.mul_apply, mem_stab.mp (stab_inv hg)]

lemma score_mul (A : Set (P n)) (σ : P n) (hg : g ∈ stabilizer c) :
    score c A (σ * g) = score c A σ := by
  unfold score
  congr 1
  refine sum_bij' (fun s _ => g * s) (fun s _ => g⁻¹ * s)
    (fun _ hs => stab_mul hg hs) (fun _ hs => stab_mul (stab_inv hg) hs)
    ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · intros; rw [mul_assoc]

lemma score_word (A : Set (P n)) (h : word c σ = word c τ) :
    score c A σ = score c A τ := by
  have hg : τ⁻¹ * σ ∈ stabilizer c := by
    apply mem_stab.mpr
    intro i
    have h' := congrFun h (σ i)
    simpa only [word, Equiv.Perm.inv_apply_self, Equiv.Perm.mul_apply] using h'.symm
  simpa using score_mul A τ hg

lemma mean_score (c : Fin n → ℕ) (A : Set (P n)) : mean (score c A) = prob A := by
  unfold prob mean score
  congr 1
  rw [← sum_div, sum_comm]
  have hi (g : P n) : ∑ σ, oneA A (σ * g) = ∑ σ, oneA A σ :=
    Equiv.sum_comp (Equiv.mulRight g) _
  simp only [hi, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (stab_pos c).ne']

lemma score_nonneg (c : Fin n → ℕ) (A : Set (P n)) (σ : P n) :
    0 ≤ score c A σ :=
  div_nonneg (sum_nonneg (fun _ _ => one_nonneg A _)) (stab_pos c).le

lemma score_le_one (c : Fin n → ℕ) (A : Set (P n)) (σ : P n) :
    score c A σ ≤ 1 := by
  refine (div_le_iff₀ (stab_pos c)).mpr ?_
  calc
    _ ≤ ∑ _g ∈ stabilizer c, (1 : ℝ) := by
      apply sum_le_sum
      intro g _
      by_cases h : σ * g ∈ A
      · rw [one_mem h]
      · rw [one_nmem h]; norm_num
    _ = _ := by simp

lemma score_legal (hc : Monotone c) (hA : NearClosed c A) (hij : i < j)
    (hw : word c σ i = word c σ j + 1) :
    score c A σ ≤ score c A (Equiv.swap i j * σ) := by
  refine div_le_div_of_nonneg_right (sum_le_sum (fun g hg => ?_)) (stab_pos c).le
  rw [mul_assoc, Equiv.swap_mul_eq_mul_swap, Equiv.swap_comm ((σ * g)⁻¹ i)]
  by_cases h : σ * g ∈ A
  · have h' : c ((σ * g)⁻¹ i) = c ((σ * g)⁻¹ j) + 1 := by
      change word c (σ * g) i = word c (σ * g) j + 1
      rwa [word_mul σ hg]
    have hlt : (σ * g)⁻¹ j < (σ * g)⁻¹ i := by
      exact lt_of_not_ge (fun hle => by have := hc hle; omega)
    have hm := hA (σ * g) _ _ hlt h'.le
      (by simp only [Equiv.Perm.apply_inv_self, hij]) h
    rw [one_mem hm, one_mem h]
  · rw [one_nmem h]
    apply one_nonneg

def large (c : Fin n → ℕ) (A : Set (P n)) (r : ℝ) :=
  {σ | r ≤ score c A σ}

lemma large_legal (hc : Monotone c) (hA : NearClosed c A) (r : ℝ) :
    LegalClosed c (large c A r) := by
  constructor
  · intro σ τ hw h
    exact le_trans h (score_word A hw).le
  · intro σ i j hij hw h
    exact le_trans h (score_legal hc hA hij hw)

lemma prob_large (c : Fin n → ℕ) {r : ℝ} (hr : 0 ≤ r) (hA : 2 * r ≤ prob A) :
    r ≤ prob (large c A r) := by
  have h : mean (score c A) ≤ mean (fun σ => r + oneA (large c A r) σ) := by
    apply mean_le
    intro σ
    by_cases hx : σ ∈ large c A r
    · rw [one_mem hx]
      exact le_add_of_nonneg_of_le hr (score_le_one _ _ _)
    · rw [one_nmem hx, add_zero]
      exact (lt_of_not_ge hx).le
  rw [mean_score, mean_add (fun _ => r), mean_const] at h
  change prob A ≤ r + prob (large c A r) at h
  linarith

end
end JLL.Window
