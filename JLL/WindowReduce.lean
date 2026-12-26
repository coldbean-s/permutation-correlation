import JLL.WindowFiber

/-!
## Transferring a uniform word estimate to every positive linear window

The short lengths are handled by adjacent sorting. For longer permutations,
use successive blocks of size `n / b`, putting the remainder in the last one.
We start this step only at `n ≥ b²`, so the last block has size at most
`2 * (n / b)`.
-/

namespace JLL.Window
open Finset
noncomputable section
variable {n t b : ℕ} {A B : Set (P n)}

lemma mem_identity (ht : 0 < t) (hA : WindowClosed t A) (hp : 0 < prob A) :
    (1 : P n) ∈ A := by
  classical
  have hn : A.Nonempty := by
    by_contra h
    have : oneA A = fun _ => 0 := funext (fun σ => one_nmem (fun hσ => h ⟨σ, hσ⟩))
    rw [prob, this, mean_const] at hp
    exact lt_irrefl _ hp
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image A.toFinset energy (Set.toFinset_nonempty.mpr hn)
  have hs : StrictMono σ := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hij := Fin.castSucc_lt_succ i
      apply lt_of_le_of_ne _ (σ.injective.ne hij.ne)
      exact le_of_not_gt fun hgt => by
        have hd : i.succ.val ≤ i.castSucc.val + t := by simp; omega
        have hm := hA σ _ _ hij hd hgt (Set.mem_toFinset.mp hσ)
        exact not_le.mpr (swap_progress hij hgt) (hmax _ (Set.mem_toFinset.mpr hm))
  have h1 : σ = 1 := Equiv.ext (fun i => le_antisymm (hs.le_id i) (hs.id_le i))
  exact h1 ▸ Set.mem_toFinset.mp hσ

lemma atom_bound {m : ℕ} (hn : n ≤ m) (h : (1 : P n) ∈ A) :
    (1 : ℝ) / m.factorial ≤ prob A := by
  have hc : Fintype.card (P n) ≤ m.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_le hn
  have hsum : 1 ≤ ∑ σ, oneA A σ := by
    rw [← one_mem h]
    exact single_le_sum (fun σ _ => one_nonneg A σ) (mem_univ _)
  exact div_le_div₀ (le_trans zero_le_one hsum) hsum (by positivity) (by exact_mod_cast hc)

/-- The precise word estimate used in this reduction. There are `b` colours
and each occurs at least `n / (2 * b)` times in the real-valued sense. -/
def Balanced (b : ℕ) (c : Fin n → ℕ) : Prop :=
  Monotone c ∧ (∀ i, c i < b) ∧
    (∀ k < b, n ≤ 2 * b * (univ.filter (fun i => c i = k)).card)

def WordEstimate : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧
    ∀ n : ℕ, ∀ c : Fin n → ℕ, Balanced b c → IntersectBound (LegalClosed c) δ β

def colouring (b : ℕ) (i : Fin n) := min (i.val / (n / b)) (b - 1)

lemma size_pos (hb : 2 ≤ b) (hn : b * b ≤ n) : b ≤ n / b :=
  (Nat.le_div_iff_mul_le (by omega)).mpr hn

lemma balanced (hb : 2 ≤ b) (hn : b * b ≤ n) : Balanced b (colouring (n := n) b) := by
  have hs : 0 < n / b := lt_of_lt_of_le (by omega) (size_pos hb hn)
  refine ⟨fun i j hij => min_le_min (Nat.div_le_div_right hij) le_rfl,
    fun i => lt_of_le_of_lt (min_le_right _ _) (by omega), ?_⟩
  intro k hk
  let f (i : Fin (n / b)) : Fin n := ⟨k * (n / b) + i.val, by
    have hx := Nat.mul_le_mul_right (n / b) hk
    rw [Nat.succ_mul] at hx
    have := Nat.mul_div_le n b
    omega⟩
  have he (i : Fin (n / b)) : colouring b (f i) = k := by
    have he' : (f i).val / (n / b) = k := by
      apply Nat.div_eq_of_lt_le
      · exact Nat.le_add_right _ _
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left i.isLt _
    rw [colouring, he', min_eq_left (by omega)]
  have hcard : n / b ≤ (univ.filter (fun i : Fin n => colouring b i = k)).card := by
    have hf : Function.Injective f := by
      intro i j h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    simpa using card_le_card_of_injOn (s := univ) (t := univ.filter (fun i => colouring b i = k))
      f (fun i _ => mem_filter.mpr ⟨mem_univ _, he i⟩) hf.injOn
  calc
    _ ≤ b * (n / b + 1) := (Nat.lt_mul_div_succ n (by omega)).le
    _ ≤ b * (2 * (univ.filter (fun i : Fin n => colouring b i = k)).card) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma near_of_window (hb : 2 ≤ b) (hn : b * b ≤ n) (ht : 3 * (n / b) ≤ t)
    (hA : WindowClosed t A) : NearClosed (colouring b) A := by
  intro σ i j hij hc
  apply hA σ i j hij
  have hs := size_pos hb hn
  have hs' : 0 < n / b := by omega
  have hi := Nat.div_mul_le_self i.val (n / b)
  unfold colouring at hc
  rcases le_or_gt (j.val / (n / b)) (i.val / (n / b) + 1) with h | h
  · have hj := (Nat.div_lt_iff_lt_mul hs').mp (show j.val / (n / b) < i.val / (n / b) + 2 from by omega)
    rw [Nat.add_mul] at hj
    omega
  · have he : b ≤ i.val / (n / b) + 2 := by omega
    have hx := Nat.mul_le_mul_right (n / b) he
    rw [Nat.add_mul] at hx
    have hlim := Nat.lt_mul_div_succ n (show 0 < b by omega)
    rw [Nat.mul_add, Nat.mul_one] at hlim
    omega

def PositiveWindow : Prop :=
  ∀ lam ε : ℝ, 0 < lam → 0 < ε → ∃ β : ℝ, 0 < β ∧
    ∀ n t : ℕ, lam * n ≤ t → IntersectBound (n := n) (WindowClosed t) ε β

theorem reduce_window (hAssoc : ∀ m, CapAssociation m)
    (hWord : WordEstimate) : PositiveWindow := by
  intro lam ε hlam hε
  obtain ⟨b, hb⟩ := exists_nat_gt (max (3 / lam) 2)
  have hb' : 2 ≤ b := by
    have hx : (2 : ℝ) < b := (le_max_right _ _).trans_lt hb
    exact_mod_cast hx.le
  have hb'' : 3 ≤ (b : ℝ) * lam :=
    ((div_lt_iff₀ hlam).mp ((le_max_left _ _).trans_lt hb)).le
  have hr : 0 < ε / 2 := by positivity
  obtain ⟨β, hβ, hw⟩ := hWord b hb' _ hr
  refine ⟨min (1 / (↑(b * b).factorial : ℝ)) (ε / 2 * (ε / 2) * β), by positivity, ?_⟩
  intro m t ht A B hA hB hpA hpB
  by_cases hn : b * b ≤ m
  · have hwin : 3 * (m / b) ≤ t := by
      have hd : (b : ℝ) * ↑(m / b) ≤ m := by exact_mod_cast Nat.mul_div_le m b
      have hx : 3 * (↑(m / b) : ℝ) ≤ t := by
        calc
          _ ≤ (↑b * lam) * ↑(m / b) := mul_le_mul_of_nonneg_right hb'' (by positivity)
          _ = lam * (↑b * ↑(m / b)) := by ring
          _ ≤ lam * ↑m := mul_le_mul_of_nonneg_left hd hlam.le
          _ ≤ _ := ht
      exact_mod_cast hx
    have hbal := balanced hb' hn
    have hh := transfer (hAssoc m) hbal.1 hr.le (hw m _ hbal)
    exact min_le_of_right_le (hh A B (near_of_window hb' hn hwin hA)
      (near_of_window hb' hn hwin hB) (by linarith) (by linarith))
  · have hi {C : Set (P m)} (hC : WindowClosed t C) (hpc : ε ≤ prob C) : (1 : P m) ∈ C := by
      by_cases hm : m = 0
      · subst m
        by_contra hc
        have hem : oneA C = fun _ => 0 := funext (fun σ => one_nmem (by
          rw [Subsingleton.elim σ 1]
          exact hc))
        rw [prob, hem, mean_const] at hpc
        linarith
      have hpos : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht
      exact mem_identity (Nat.cast_pos.mp hpos) hC (hε.trans_le hpc)
    exact min_le_of_left_le (atom_bound (le_of_not_ge hn) ⟨hi hA hpA, hi hB hpB⟩)

end
end JLL.Window
