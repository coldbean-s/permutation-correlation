import JLL.BoundaryBase

/-!
## Second moment estimate for the boundary intervals

For a fixed colour, subtract its population proportion from the indicator at
each position. The centered variables sum to zero and are exchangeable, so
their pairwise covariances are nonpositive. The second moment of their sum
over any fixed set of positions is therefore at most the size of that set.
-/

namespace JLL.Window
open Finset
noncomputable section
variable {n : ℕ}

namespace Boundary

def freq (c : Fin n → ℕ) (k : ℕ) : ℝ :=
  ((univ.filter (fun i => c i = k)).card : ℝ) / n

def centered (c : Fin n → ℕ) (k : ℕ) (i : Fin n) (σ : P n) : ℝ :=
  (if word c σ i = k then 1 else 0) - freq c k

lemma mean_sum {α : Type} (S : Finset α) (f : α → P n → ℝ) :
    mean (fun σ => ∑ i ∈ S, f i σ) = ∑ i ∈ S, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

lemma centered_sum (c : Fin n → ℕ) (k : ℕ) (σ : P n) (S : Finset (Fin n)) :
    ∑ i ∈ S, centered c k i σ =
      ((S.filter fun i => word c σ i = k).card : ℝ) - S.card * freq c k := by
  simp only [centered, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul]

lemma sum_zero (c : Fin n → ℕ) (k : ℕ) (σ : P n) :
    ∑ i, centered c k i σ = 0 := by
  have h : (∑ i, if word c σ i = k then (1 : ℝ) else 0) =
      ∑ i, if c i = k then (1 : ℝ) else 0 :=
    Equiv.sum_comp σ⁻¹ (fun i => if c i = k then (1 : ℝ) else 0)
  cases n with
  | zero => simp
  | succ n =>
    simp only [centered, sum_sub_distrib, h, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, sum_boole, freq]
    rw [mul_div_cancel₀ _ (by positivity), sub_self]

lemma cross_eq (c : Fin n → ℕ) (k : ℕ) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) :
    mean (fun σ => centered c k i σ * centered c k j σ) =
      mean (fun σ => centered c k i σ * centered c k l σ) := by
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap j l)) _ _ fun σ => ?_
  simp [centered, word, Equiv.swap_apply_of_ne_of_ne hij hil]

lemma cross_nonpos (c : Fin n → ℕ) (k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    mean (fun σ => centered c k i σ * centered c k j σ) ≤ 0 := by
  by_contra! h
  have hp : 0 < ∑ l, mean (fun σ => centered c k i σ * centered c k l σ) := by
    refine sum_pos' (fun l _ => ?_) ⟨j, mem_univ _, h⟩
    by_cases hil : i = l
    · subst l
      rw [← mean_const (n := n) 0]
      exact mean_le fun σ => mul_self_nonneg _
    · exact h.le.trans (cross_eq c k hij hil).le
  rw [← mean_sum] at hp
  simp only [← mul_sum, sum_zero, mul_zero, mean_const, lt_self_iff_false] at hp

lemma diag_le (c : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    mean (fun σ => centered c k i σ * centered c k i σ) ≤ 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hlo : 0 ≤ freq c k := by unfold freq; positivity
  have hhi : freq c k ≤ 1 := by
    apply (div_le_one hn).mpr
    exact_mod_cast (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin n)).le
  rw [← mean_const (n := n) 1]
  apply mean_le
  intro σ
  rw [← sq]
  simpa using (sq_le_sq' (a := centered c k i σ) (b := (1 : ℝ))
    (by unfold centered; split <;> linarith)
    (by unfold centered; split <;> linarith))

theorem second_moment (c : Fin n → ℕ) (k : ℕ) (S : Finset (Fin n)) :
    mean (fun σ => (∑ i ∈ S, centered c k i σ) ^ 2) ≤ S.card := by
  simp only [sq, sum_mul_sum, mean_sum]
  have bound (i : Fin n) (hi : i ∈ S) :
      ∑ j ∈ S, mean (fun σ => centered c k i σ * centered c k j σ) ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ S, if j = i then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j
          rw [if_pos rfl]
          exact diag_le c k i
        · rw [if_neg h]
          exact cross_nonpos c k (Ne.symm h)
      _ = 1 := by simp [hi]
  simpa using sum_le_sum bound

variable {b m k : ℕ} {c : Fin n → ℕ}

lemma freq_lb (hc : Balanced b c) (hn : 0 < n) (hk : k < b) :
    1 ≤ 2 * (b : ℝ) * freq c k := by
  rw [freq, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast (hc.2.2 k hk)

theorem few (hc : Balanced b c) (hk : k < b) (S : Finset (Fin n))
    (hS : 0 < S.card) (hm : 4 * b * m ≤ S.card) {δ : ℝ}
    (hδ : (4 * (b : ℝ)) ^ 2 ≤ S.card * δ) :
    prob {σ | (S.filter fun i => word c σ i = k).card < m} ≤ δ := by
  have hn : 0 < n := hS.trans_le ((card_le_univ S).trans (Fintype.card_fin n).le)
  let A : Set (P n) := {σ | (S.filter fun i => word c σ i = k).card < m}
  have hm' : 4 * (b : ℝ) * m ≤ S.card := by exact_mod_cast hm
  have hsq : (S.card : ℝ) ^ 2 * prob A ≤
      (4 * (b : ℝ)) ^ 2 * mean (fun σ => (∑ i ∈ S, centered c k i σ) ^ 2) := by
    rw [prob, ← mean_mul, ← mean_mul]
    apply mean_le
    intro σ
    by_cases ha : σ ∈ A
    · rw [one_mem ha, mul_one, centered_sum, ← mul_pow, ← neg_sq (4 * (b : ℝ) * _)]
      have h1 := mul_le_mul_of_nonneg_left (freq_lb hc hn hk) (Nat.cast_nonneg (α := ℝ) S.card)
      have h2 : ((S.filter fun i => word c σ i = k).card : ℝ) ≤ m :=
        Nat.cast_le.mpr (Nat.le_of_lt ha)
      apply pow_le_pow_left₀ (by positivity)
      linarith only [h1, (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (b : ℝ) by positivity)).trans hm']
    · rw [one_nmem ha, mul_zero]
      positivity
  apply le_of_mul_le_mul_left _ (show 0 < (S.card : ℝ) ^ 2 by positivity)
  calc
    _ ≤ _ := hsq
    _ ≤ (4 * (b : ℝ)) ^ 2 * S.card :=
      mul_le_mul_of_nonneg_left (second_moment c k S) (sq_nonneg _)
    _ ≤ S.card * δ * S.card := mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = _ := by ring


lemma union_le (A B : Set (P n)) : prob (A ∪ B) ≤ prob A + prob B := by
  rw [prob, prob, prob, ← mean_add]
  apply mean_le
  intro σ
  by_cases h : σ ∈ A ∪ B
  · rw [one_mem h]
    rcases h with h | h
    · rw [one_mem h]
      exact le_add_of_nonneg_right (one_nonneg _ _)
    · rw [one_mem h]
      exact le_add_of_nonneg_left (one_nonneg _ _)
  · rw [one_nmem h]
    exact add_nonneg (one_nonneg _ _) (one_nonneg _ _)

lemma range_le (A : ℕ → Set (P n)) (b : ℕ) (δ : ℝ) (h : ∀ k < b, prob (A k) ≤ δ) :
    prob {σ | ∃ k < b, σ ∈ A k} ≤ b * δ := by
  calc
    _ ≤ mean (fun σ => ∑ k ∈ range b, oneA (A k) σ) := by
      apply mean_le
      intro σ
      by_cases ha : σ ∈ {σ | ∃ k < b, σ ∈ A k}
      · rw [one_mem ha]
        obtain ⟨k, hk, hak⟩ := ha
        rw [← one_mem hak]
        exact single_le_sum (fun i _ => one_nonneg _ _) (mem_range.mpr hk)
      · rw [one_nmem ha]
        exact sum_nonneg fun _ _ => one_nonneg _ _
    _ = ∑ k ∈ range b, prob (A k) := mean_sum _ (fun k => oneA (A k))
    _ ≤ ∑ _k ∈ range b, δ := sum_le_sum (fun k hk => h k (mem_range.mp hk))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]

lemma interval_card (a d : ℕ) (h : d ≤ n) :
    (univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < d)).card = d - a := by
  rw [← Nat.card_Ico]
  refine card_bij' (fun i _ => i.val) (fun k hk => ⟨k, (mem_Ico.mp hk).2.trans_le h⟩)
    (fun i hi => mem_Ico.mpr (mem_filter.mp hi).2)
    (fun k hk => mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hk⟩)
    (by intros; rfl) (by intros; rfl)

lemma bad_le (hc : Balanced b c) {l L : ℕ} (hn : l + L ≤ n)
    (hL : 0 < L) (hm : 4 * b * m ≤ L) {δ : ℝ} (hδ : (4 * (b : ℝ)) ^ 2 ≤ L * δ) :
    prob (bad b m l L c) ≤ b * (δ + δ) := by
  let A (k : ℕ) : Set (P n) :=
    {σ | (univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < l + L ∧ word c σ i = k)).card < m}
  let B (k : ℕ) : Set (P n) :=
    {σ | (univ.filter (fun i : Fin n =>
      n ≤ i.val + (l + L) ∧ i.val + l < n ∧ word c σ i = k)).card < m}
  refine range_le (fun k => A k ∪ B k) b (δ + δ) fun k hk => ?_
  refine (union_le (A k) (B k)).trans (add_le_add ?_ ?_)
  · let S := univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < l + L)
    have hs : S.card = L := (interval_card l _ hn).trans (by omega)
    have hp := few (m := m) hc hk S (hs.symm ▸ hL) (hs.symm ▸ hm) (δ := δ) (by rwa [hs])
    simpa only [A, S, filter_filter, and_assoc] using hp
  · let S := univ.filter (fun i : Fin n => n ≤ i.val + (l + L) ∧ i.val + l < n)
    have hs : S.card = L := by
      have he : S = univ.filter
          (fun i : Fin n => n - (l + L) ≤ i.val ∧ i.val < n - l) := by
        ext i
        simp only [S, mem_filter, mem_univ, true_and]
        omega
      rw [he, interval_card _ _ (Nat.sub_le n l)]
      omega
    have hp := few (m := m) hc hk S (hs.symm ▸ hL) (hs.symm ▸ hm) (δ := δ) (by rwa [hs])
    simpa only [B, S, filter_filter, and_assoc] using hp


end Boundary

/-- Take two reflected outer intervals and, farther in, two reflected supply
intervals. Uniformly in n, all four contain the required copies of every colour
except on a set of probability at most δ. -/
lemma boundary (b m : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L S N : ℕ, m ≤ L ∧ L + m ≤ S ∧ 2 * (L + m + S) ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ c : Fin n → ℕ, Balanced b c →
        prob (bad b m 0 L c ∪ bad b (L + m) (L + m) S c) ≤ δ := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  let ε : ℝ := δ / (4 * b)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 * (b : ℝ)) ^ 2 / ε)
  let L := M + 4 * b * m + m + 1
  let S := 4 * b * (L + m) + (L + m)
  have hL : 0 < L := by unfold L; omega
  have hl : M ≤ L := by unfold L; omega
  have hs : L + m ≤ S := by unfold S; omega
  have hbound (K : ℕ) (hK : M ≤ K) : (4 * (b : ℝ)) ^ 2 ≤ K * ε :=
    (div_le_iff₀ he).mp (hM.le.trans (Nat.cast_le.mpr hK))
  refine ⟨L, S, 2 * (L + m + S), by unfold L; omega, hs, le_rfl, ?_⟩
  intro n hn c hc
  refine (Boundary.union_le _ _).trans ?_
  calc
    _ ≤ b * (ε + ε) + b * (ε + ε) :=
      add_le_add (Boundary.bad_le hc (by omega) hL (by unfold L; omega) (hbound L hl))
        (Boundary.bad_le hc (by omega) (by omega) (by unfold S; omega) (hbound S (by omega)))
    _ = δ := by
      unfold ε
      field_simp
      ring

end
end JLL.Window
