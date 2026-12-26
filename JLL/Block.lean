import JLL.BlockBase
import Mathlib.Algebra.Order.Chebyshev

/-! Block association by induction on the interval, conditioning on its first entry.
The fibre means of both functions are decreasing in the entry at the first site. -/
open Finset
noncomputable section
namespace JLL
open Shuffle
variable {n : ℕ} {l r a : Fin n} {s t : P n} {f g : P n → ℝ}

private lemma fibre_equal (ha : a.val = l.val + 1) (hs : s ∈ block l r)
    (ht : t ∈ block l r) (he : s l = t l) (x : P n) :
    avgI a r f (x * s) = avgI a r f (x * t) := by
  have hm : s⁻¹ * t ∈ block a r := by
    refine mem_block.mpr fun k hk => ?_
    by_cases h : k = l
    · rw [h, Equiv.Perm.mul_apply, ← he, Equiv.Perm.inv_apply_self]
    apply mem_block.mp (mul_mem (inv_mem hs) ht)
    simp only [mem_Icc] at hk ⊢
    omega
  simpa [mul_assoc] using (avgI_invariant hm f (x*s)).symm


lemma DownOn.restrict {b : Fin n} (hf : DownOn l r f) (h : Icc a b ⊆ Icc l r) :
    DownOn a b f := fun x i j hi hj => hf x i j (h hi) (h hj)

lemma DownOn.avg {b : Fin n} (hf : DownOn l r f) (hsub : Icc a b ⊆ Icc l r) :
    DownOn l r (avgI a b f) := by
  intro x i j hi hj hij hji
  by_cases h : i ∈ Icc a b ∧ j ∈ Icc a b
  · rw [avgI_invariant (swap_block h.1 h.2)]
  apply div_le_div_of_nonneg_right _ (block_pos _ _).le
  apply sum_le_sum
  intro s hs
  rw [commute_swap]
  have hm := inv_mem hs
  exact hf _ _ _ (maps_interval (block_subset hsub hm) hi) (maps_interval (block_subset hsub hm) hj)
    (block_order hij h hm) (by simpa using hji)

private lemma fibre_mono (hl : l < r) (ha : a.val = l.val + 1)
    (hs : s ∈ block l r) (ht : t ∈ block l r) (hf : DownOn l r f)
    (x : P n) (he : (x*t) l ≤ (x*s) l) :
    avgI a r f (x*s) ≤ avgI a r f (x*t) := by
  rcases he.eq_or_lt with h|h
  · exact (fibre_equal ha hs ht (x.injective h.symm) x).le
  let q := s⁻¹ (t l)
  have hq : q ∈ Icc l r :=
    maps_interval (inv_mem hs) (maps_interval ht (mem_Icc.mpr ⟨le_rfl, hl.le⟩))
  have heq : s q = t l := Equiv.Perm.apply_inv_self _ _
  have hlt : l < q := lt_of_le_of_ne (mem_Icc.mp hq).1 <| by
    intro hlq
    rw [← hlq] at heq
    simp only [Equiv.Perm.mul_apply, heq, lt_self_iff_false] at h
  have h' := hf.avg (a := a) (b := r) (Icc_subset_Icc (by omega) le_rfl)
    (x*s) l q (mem_Icc.mpr ⟨le_rfl, hl.le⟩) hq hlt (by rwa [Equiv.Perm.mul_apply, heq])
  rw [mul_assoc] at h'
  exact h'.trans_eq (fibre_equal ha (mul_mem hs (swap_mem hq)) ht
    (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, heq]) x)

private lemma fibre_corr (hl : l < r) (ha : a.val = l.val + 1)
    (hf : DownOn l r f) (hg : DownOn l r g) (x : P n) :
    avgI l r (avgI a r f) x * avgI l r (avgI a r g) x ≤
      avgI l r (avgI a r f * avgI a r g) x := by
  have hm : MonovaryOn (fun s => avgI a r f (x*s))
      (fun s => avgI a r g (x*s)) (block l r) := by
    intro s hs t ht h
    rcases le_total ((x*t) l) ((x*s) l) with hc|hc
    · exact fibre_mono hl ha hs ht hf x hc
    exact (not_le.mpr h (fibre_mono hl ha ht hs hg x hc)).elim
  have hc := hm.sum_mul_sum_le_card_mul_sum
  have hp := block_pos l r
  have divs {u v w c : ℝ} (hc : 0 < c) (h : u*v ≤ c*w) : (u/c)*(v/c) ≤ w/c := by
    rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right hc, div_le_iff₀ hc, mul_comm w]
    exact h
  exact divs hp hc

private lemma block_short (hl : ¬ l < r) : block l r = {1} := by
  ext s
  rw [mem_singleton]
  constructor
  · intro hs
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Icc l r
    · have ht := maps_interval hs hi
      simp only [mem_Icc] at hi ht
      change s i = i
      omega
    exact mem_block.mp hs i hi
  rintro rfl
  exact mem_block.mpr (by intros; rfl)

theorem avgI_assoc_on (l r : Fin n) (hf : DownOn l r f) (hg : DownOn l r g) (x : P n) :
    avgI l r f x * avgI l r g x ≤ avgI l r (f*g) x := by
  by_cases hl : l < r
  · let a : Fin n := ⟨l.val + 1, by omega⟩
    have ha : a.val = l.val + 1 := rfl
    have sub : Icc a r ⊆ Icc l r := Icc_subset_Icc (by omega) le_rfl
    have h := fibre_corr hl ha hf hg x
    rw [avgI_sub sub, avgI_sub sub] at h
    refine h.trans ?_
    have ih : avgI a r f * avgI a r g ≤ avgI a r (f*g) :=
      fun y => avgI_assoc_on a r (hf.restrict sub) (hg.restrict sub) y
    exact (avgI_mono l r ih x).trans_eq (congrFun (avgI_sub sub (f*g)) x)
  simp [avgI, block_short hl]
termination_by r.val - l.val
decreasing_by omega


theorem avgI_assoc (l r : Fin n) (hf : Down f) (hg : Down g) (x : P n) :
    avgI l r f x * avgI l r g x ≤ avgI l r (f*g) x :=
  avgI_assoc_on l r (fun s i j _ _ => hf s i j) (fun s i j _ _ => hg s i j) x

lemma avgI_sq (l r : Fin n) (f g : P n → ℝ) :
    ∑ x, avgI l r f x * avgI l r g x = ∑ x, f x * avgI l r g x := by
  rw [← avgI_adjoint l r f, avgI_sub (Finset.Subset.refl _)]

theorem avgI_enlarge {b : Fin n} (h : Icc l r ⊆ Icc a b)
    (hf : Down f) (hg : Down g) :
    ∑ x, f x * avgI a b g x ≤ ∑ x, f x * avgI l r g x := by
  have he := sum_le_sum (s := univ)
    (fun x _ => avgI_assoc a b (hf.avg l r) (hg.avg l r) x)
  simp only [avgI_sub h, avgI_total, Pi.mul_apply, avgI_sq] at he
  exact he
end JLL
