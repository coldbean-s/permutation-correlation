import JLL.WindowReduce
import JLL.Block

/-! A change confined to a bounded set of sites has bounded cost. -/
namespace JLL.Window
open Finset
noncomputable section
variable {n : ℕ} {c : Fin n → ℕ} {x y : P n} {D : Finset (Fin n)}

def acts (D : Finset (Fin n)) : Finset (P n) :=
  univ.filter (fun s => ∀ i, i ∉ D → s i = i)

lemma mem_acts {s : P n} : s ∈ acts D ↔ ∀ i, i ∉ D → s i = i := by simp [acts]

lemma rearrange (he : ∀ i, i ∉ D → c (x i) = c (y i)) :
    ∃ s ∈ acts D, ∀ i, c (x (s i)) = c (y i) := by
  let T := univ.filter (fun s : P n => ∀ i, c (x (s i)) = c (y i))
  have nt : T.Nonempty := ⟨x⁻¹ * y, by simp [T]⟩
  let fix (s : P n) := univ.filter (fun i => s i = i)
  obtain ⟨s, hs, hmax⟩ := exists_max_image T (fun s => (fix s).card) nt
  have hh := (mem_filter.mp hs).2
  refine ⟨s, mem_acts.mpr ?_, hh⟩
  intro i hi
  by_contra hsi
  let t : P n := Equiv.swap i (s i) * s
  have ht : t ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    rw [← hh j]
    have h : c (x i) = c (x (s i)) := (he i hi).trans (hh i).symm
    dsimp only [t, Equiv.Perm.mul_apply]
    generalize s j = k
    by_cases h₁ : k = i
    · rw [h₁, Equiv.swap_apply_left, h]
    by_cases h₂ : k = s i
    · rw [h₂, Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

  have hsub : fix s ⊂ fix t := by
    constructor
    · intro k hk
      have h := (mem_filter.mp hk).2
      have h₁ : k ≠ i := fun hk' => hsi (hk' ▸ h)
      have h₂ : k ≠ s i := fun hk' => h₁ (s.injective (h.trans hk'))
      simp [fix, t, h, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    intro ht'
    exact hsi (mem_filter.mp (ht' (show i ∈ fix t by simp [fix, t]))).2
  exact not_lt.mpr (hmax t ht) (card_lt_card hsub)

lemma acts_bound (D : Finset (Fin n)) : (acts D).card ≤ D.card ^ D.card := by
  have hm (s : ↥(acts D)) (i : ↥D) : s.val i.val ∈ D := by
    by_contra h
    have he := s.val.injective (mem_acts.mp s.property _ h)
    exact h (he.symm ▸ i.property)
  let F : ↥(acts D) → (↥D → ↥D) := fun s i => ⟨s.val i.val, hm s i⟩
  have hf : Function.Injective F := by
    intro s t h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ D
    · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
    rw [mem_acts.mp s.property _ hi, mem_acts.mp t.property _ hi]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F hf


def core (n h : ℕ) := univ.filter (fun i : Fin n => h ≤ i.val ∧ i.val + h < n)
def loss (h : ℕ) : ℝ := ((2*h+1 : ℕ) : ℝ) ^ (2*h)
lemma loss_pos (h : ℕ) : 0 < loss h := by unfold loss; positivity

lemma core_ends (n h : ℕ) : ((core n h)ᶜ).card ≤ 2*h := by
  let a := univ.filter (fun i : Fin n => i.val < h)
  let b := univ.filter (fun i : Fin n => n ≤ i.val+h)
  have ha : a.card ≤ h := by
    simpa using card_le_card_of_injOn (s := a) (t := range h) Fin.val
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
  have hb : b.card ≤ h := by
    have hs : Set.InjOn (fun i : Fin n => n-1-i.val) ↑b := by
      intro i _ j _ he
      dsimp at he
      omega
    simpa using card_le_card_of_injOn (s := b) (t := range h) (fun i : Fin n => n-1-i.val)
      (fun i hi => mem_range.mpr (by dsimp only; have := (mem_filter.mp hi).2; omega)) hs
  have he : (core n h)ᶜ ⊆ a ∪ b := by
    intro i hi
    simp only [mem_compl, core, mem_filter, mem_univ, true_and] at hi
    simp only [a, b, mem_union, mem_filter, mem_univ, true_and]
    omega
  exact (card_le_card he).trans ((card_union_le a b).trans (by omega))

def Saturated (c : Fin n → ℕ) (A : Set (P n)) : Prop :=
  ∀ σ τ, word c σ = word c τ → σ ∈ A → τ ∈ A


lemma change_bound {A B : Set (P n)} (hB : Saturated c B) (h : ℕ)
    (hchange : ∀ σ ∈ A, ∃ τ ∈ B, ∀ i ∈ core n h, word c σ i = word c τ i) :
    prob A ≤ loss h * prob B := by
  let D := (core n h)ᶜ
  have hcard : ((acts D).card : ℝ) ≤ loss h := by
    have hd : D.card ≤ 2*h := core_ends n h
    unfold loss
    exact_mod_cast (acts_bound D).trans ((Nat.pow_le_pow_left (show D.card ≤ 2*h+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hd))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (prob_nonneg B))
  have hh (σ : P n) : oneA A σ ≤ ∑ s ∈ acts D, oneA B (s⁻¹ * σ) := by
    by_cases hσ : σ ∈ A
    · obtain ⟨τ, ht, he⟩ := hchange σ hσ
      obtain ⟨s, hs, he'⟩ := rearrange (D := D) (c := c) (x := σ⁻¹) (y := τ⁻¹)
        (fun i hi => he i (by simpa [D] using hi))
      have hm : s⁻¹ * σ ∈ B := by
        refine hB τ _ ?_ ht
        funext i
        simpa [word] using (he' i).symm
      rw [one_mem hσ, ← one_mem hm]
      exact single_le_sum (fun s _ => one_nonneg B (s⁻¹ * σ)) hs
    rw [one_nmem hσ]
    exact sum_nonneg (fun _ _ => one_nonneg B _)
  refine (mean_le hh).trans_eq ?_
  unfold prob mean
  rw [sum_comm]
  have hs (s : P n) : ∑ σ, oneA B (s⁻¹ * σ) = ∑ σ, oneA B σ :=
    Equiv.sum_comp (Equiv.mulLeft s⁻¹) _
  simp only [hs, sum_const, nsmul_eq_mul, mul_div_assoc]

end
end JLL.Window
