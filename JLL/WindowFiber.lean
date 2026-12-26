import JLL.WindowBase

/-!
## Association within a colour-word fibre

The group of permutations preserving an increasing colouring is a special
case of the permutations satisfying monotone upper bounds. Sort each block
of one representative, then pull events back along that representative.
-/

namespace JLL.Window
open Finset
noncomputable section

variable {n : ℕ} {c : Fin n → ℕ} {σ τ : P n} {i j : Fin n} {A B : Set (P n)}

def cap (c : Fin n → ℕ) (i : Fin n) :=
  (univ.filter (fun j => c j ≤ c i)).max' ⟨i, by simp⟩

lemma cap_le (c : Fin n → ℕ) (i : Fin n) : c (cap c i) ≤ c i :=
  (mem_filter.mp (max'_mem (univ.filter (fun j => c j ≤ c i)) ⟨i, by simp⟩)).2

lemma le_cap (h : c i ≤ c j) : i ≤ cap c j :=
  le_max' (univ.filter (fun k => c k ≤ c j)) i (mem_filter.mpr ⟨mem_univ _, h⟩)

lemma monotone_cap (hc : Monotone c) : Monotone (cap c) :=
  fun i _ h => le_cap ((cap_le c i).trans (hc h))

lemma allowed_cap (hc : Monotone c) : allowed (cap c) = stabilizer c := by
  ext g
  rw [mem_stab]
  simp only [allowed, mem_filter, mem_univ, true_and]
  refine ⟨fun h i => ?_, fun h j => le_cap (h j).le⟩
  have hk (k : Fin n) : c (g k) ≤ c k := (hc (h k)).trans (cap_le c _)
  exact (hk i).eq_or_lt.resolve_right fun hlt =>
    (Equiv.sum_comp g c).not_lt (sum_lt_sum (fun k _ => hk k) ⟨i, mem_univ i, hlt⟩)

/-- Strict progress under any sorting transposition. -/
def energy (σ : P n) : ℕ := ∑ k, k.val * (σ k).val

lemma swap_progress (hij : i < j) (hσ : σ j < σ i) :
    energy σ < energy (σ * Equiv.swap i j) := by
  have hj : j ∈ (univ : Finset (Fin n)).erase i := by simp [hij.ne']
  have eq (τ : P n) : energy τ =
      ∑ k ∈ (univ.erase i).erase j, k.val * (τ k).val
      + j.val * (τ j).val + i.val * (τ i).val := by
    rw [sum_erase_add _ (fun k => k.val * (τ k).val) hj,
        sum_erase_add _ (fun k => k.val * (τ k).val) (mem_univ _)]
    rfl
  have eq' : ∑ k ∈ (univ.erase i).erase j, k.val * ((σ * Equiv.swap i j) k).val =
      ∑ k ∈ (univ.erase i).erase j, k.val * (σ k).val := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkj, hki⟩ := mem_erase.mp hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hki).1 hkj]
  rw [eq, eq (σ * _), eq', Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  change i.val < j.val at hij
  change (σ j).val < (σ i).val at hσ
  nlinarith

def BlockSorted (c : Fin n → ℕ) (x : P n) : Prop :=
  ∀ i j : Fin n, i < j → c i = c j → x i < x j

lemma sorted_rep (c : Fin n → ℕ) (σ : P n) :
    ∃ x : P n, word c x = word c σ ∧ BlockSorted c x := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ (fun s => energy (σ * s)) (stab_nonempty c)
  refine ⟨σ * s, word_mul σ hs, fun i j hij he => ?_⟩
  apply lt_of_le_of_ne _ ((σ * s).injective.ne hij.ne)
  exact le_of_not_gt fun hgt => by
    have hi := hmax _ (stab_mul hs (stab_swap he))
    rw [← mul_assoc] at hi
    exact not_le.mpr (swap_progress hij hgt) hi

lemma stable_sort (hc : Monotone c) (hσ : σ ∈ stabilizer c)
    (hij : i < j) (hinv : σ j < σ i) : c i = c j := by
  apply le_antisymm (hc hij.le)
  rw [← mem_stab.mp hσ i, ← mem_stab.mp hσ j]
  exact hc hinv.le

def pull (c : Fin n → ℕ) (x : P n) (A : Set (P n)) (σ : P n) : ℝ :=
  if σ ∈ stabilizer c then oneA A (x * σ) else 0

lemma down_pull (hc : Monotone c) (hx : BlockSorted c τ) (hA : NearClosed c A) :
    Down (pull c τ A) := by
  intro σ i j hij hinv
  unfold pull
  by_cases hσ : σ ∈ stabilizer c
  · have he := stable_sort hc hσ hij hinv
    rw [if_pos hσ, if_pos (stab_mul hσ (stab_swap he)), ← mul_assoc]
    by_cases h : τ * σ ∈ A
    · have hi : (τ * σ) j < (τ * σ) i := hx _ _ hinv (by
        rw [mem_stab.mp hσ _, mem_stab.mp hσ _, he])
      rw [one_mem h, one_mem (hA _ _ _ hij (by omega) hi h)]
    rw [one_nmem h]
    apply one_nonneg
  rw [if_neg hσ]
  split
  · apply one_nonneg
  · exact le_rfl

lemma one_inter (A B : Set (P n)) (σ : P n) :
    oneA A σ * oneA B σ = oneA (A ∩ B) σ := by
  classical
  by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [oneA, Set.indicator, ha, hb]

lemma sum_pull (c : Fin n → ℕ) (x : P n) (A : Set (P n)) :
    ∑ g ∈ stabilizer c, pull c x A g = ∑ g ∈ stabilizer c, oneA A (x * g) :=
  sum_congr rfl (fun _ hg => if_pos hg)

lemma sum_pull_inter (c : Fin n → ℕ) (x : P n) (A B : Set (P n)) :
    ∑ g ∈ stabilizer c, pull c x A g * pull c x B g =
      ∑ g ∈ stabilizer c, oneA (A ∩ B) (x * g) :=
  sum_congr rfl (fun g hg => by rw [pull, pull, if_pos hg, if_pos hg, one_inter])

/-- This is precisely the finite association inequality for increasing caps. -/
def CapAssociation (n : ℕ) : Prop :=
  ∀ {d : Fin n → Fin n}, Monotone d → (∀ i, i ≤ d i) →
    ∀ {f g : P n → ℝ}, Down f → Down g →
    (∑ σ ∈ allowed d, f σ) * (∑ σ ∈ allowed d, g σ) ≤
      ((allowed d).card : ℝ) * ∑ σ ∈ allowed d, f σ * g σ

lemma score_assoc (hAssoc : CapAssociation n) (hc : Monotone c)
    (hA : NearClosed c A) (hB : NearClosed c B) (σ : P n) :
    score c A σ * score c B σ ≤ score c (A ∩ B) σ := by
  obtain ⟨x, hw, hx⟩ := sorted_rep c σ
  have hi := hAssoc (monotone_cap hc) (fun i => le_cap le_rfl)
    (down_pull hc hx hA) (down_pull hc hx hB)
  rw [allowed_cap hc, sum_pull, sum_pull, sum_pull_inter, mul_comm ((stabilizer c).card : ℝ)] at hi
  rw [← score_word A hw, ← score_word B hw, ← score_word (A ∩ B) hw]
  unfold score
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (stab_pos c) (stab_pos c)) (stab_pos c),
      ← mul_assoc _ ((stabilizer c).card : ℝ)]
  exact mul_le_mul_of_nonneg_right hi (stab_pos c).le

def IntersectBound (F : Set (P n) → Prop) (r β : ℝ) : Prop :=
  ∀ A B : Set (P n), F A → F B → r ≤ prob A → r ≤ prob B → β ≤ prob (A ∩ B)

/-- A legal-exchange bound transfers to consecutive position blocks. -/
theorem transfer (hAssoc : CapAssociation n) (hc : Monotone c) {r β : ℝ} (hr : 0 ≤ r)
    (hw : IntersectBound (LegalClosed c) r β) :
    IntersectBound (NearClosed c) (2 * r) (r * r * β) := by
  intro A B hA hB hpa hpb
  let E := large c A r ∩ large c B r
  have hp : β ≤ prob E :=
    hw _ _ (large_legal hc hA r) (large_legal hc hB r)
      (prob_large c hr hpa) (prob_large c hr hpb)
  calc
    _ ≤ r * r * prob E := mul_le_mul_of_nonneg_left hp (mul_nonneg hr hr)
    _ = mean (fun σ => r * r * oneA E σ) := (mean_mul _ _).symm
    _ ≤ mean (score c (A ∩ B)) := by
      apply mean_le
      intro σ
      by_cases h : σ ∈ E
      · rw [one_mem h, mul_one]
        exact le_trans (mul_le_mul h.1 h.2 hr (score_nonneg _ _ _))
          (score_assoc hAssoc hc hA hB σ)
      · rw [one_nmem h, mul_zero]
        exact score_nonneg _ _ _
    _ = prob (A ∩ B) := mean_score c _

end
end JLL.Window
