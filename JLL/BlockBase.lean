import JLL.Shuffle
open Finset
noncomputable section
namespace JLL
variable {n : ℕ} {l r : Fin n} {s t : P n}

def DownOn (l r : Fin n) (f : P n → ℝ) : Prop :=
  ∀ (σ : P n) (i j : Fin n), i ∈ Icc l r → j ∈ Icc l r → i < j → σ j < σ i →
    f σ ≤ f (σ * Equiv.swap i j)


open Shuffle

lemma block_pos (l r : Fin n) : 0 < ((block l r).card : ℝ) :=
  lt_of_le_of_ne (by positivity) (block_card_ne l r).symm

lemma avgI_invariant (hs : s ∈ block l r) (f : P n → ℝ) (x : P n) :
    avgI l r f (x*s) = avgI l r f x := by
  unfold avgI
  congr 1
  refine sum_bij' (fun t _ => s*t) (fun t _ => s⁻¹*t)
    (fun _ ht => mul_mem hs ht) (fun _ ht => mul_mem (inv_mem hs) ht)
    (by intros; simp) (by intros; simp) (by intros; rw [mul_assoc])

lemma avgI_mono (l r : Fin n) {f g : P n → ℝ} (h : f ≤ g) :
    avgI l r f ≤ avgI l r g :=
  fun _ => div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => h _)) (block_pos _ _).le

lemma avgI_const (l r : Fin n) (c : ℝ) : avgI l r (fun _ => c) = fun _ => c := by
  ext x
  simp only [avgI, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (block_card_ne _ _)

lemma block_subset {a b : Fin n} (h : Icc a b ⊆ Icc l r) : block a b ⊆ block l r :=
  fun _ ht => mem_block.mpr fun k hk => mem_block.mp ht k (mt (@h k) hk)

lemma avgI_sub {a b : Fin n} (h : Icc a b ⊆ Icc l r) (f : P n → ℝ) :
    avgI l r (avgI a b f) = avgI l r f := by
  ext x
  unfold avgI
  rw [← sum_div, sum_comm]
  simp_rw [mul_assoc]
  have he (v : P n) (hv : v ∈ block a b) :
      ∑ u ∈ block l r, f (x * (u * v)) = ∑ u ∈ block l r, f (x * u) :=
    block_sum_mul (block_subset h hv) (fun u => f (x * u))
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (block_card_ne _ _)]

lemma swap_block {i j : Fin n} (hi : i ∈ Icc l r) (hj : j ∈ Icc l r) :
    Equiv.swap i j ∈ block l r := by
  refine mem_block.mpr fun k hk => Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun he => hk (he.symm ▸ hi)
  · exact fun he => hk (he.symm ▸ hj)


lemma block_order {i j : Fin n} (hij : i < j) (h : ¬(i ∈ Icc l r ∧ j ∈ Icc l r))
    (hs : s ∈ block l r) : s i < s j := by
  by_cases hi : i ∈ Icc l r
  · have hj : j ∉ Icc l r := fun hj => h ⟨hi, hj⟩
    rw [mem_block.mp hs j hj]
    have ht := maps_interval hs hi
    simp only [mem_Icc] at hi hj ht
    omega
  rw [mem_block.mp hs i hi]
  by_cases hj : j ∈ Icc l r
  · have ht := maps_interval hs hj
    simp only [mem_Icc] at hi hj ht
    omega
  rw [mem_block.mp hs j hj]
  exact hij

lemma commute_swap (x s : P n) (i j : Fin n) :
    x * Equiv.swap i j * s = x * s * Equiv.swap (s⁻¹ i) (s⁻¹ j) := by
  ext k
  simp only [Equiv.Perm.mul_apply, ← s.injective.swap_apply, Equiv.Perm.apply_inv_self]

lemma Down.avg {f : P n → ℝ} (hf : Down f) (l r : Fin n) : Down (avgI l r f) := by
  intro x i j hij hji
  by_cases h : i ∈ Icc l r ∧ j ∈ Icc l r
  · rw [avgI_invariant (swap_block h.1 h.2)]
  apply div_le_div_of_nonneg_right _ (block_pos _ _).le
  apply sum_le_sum
  intro s hs
  rw [commute_swap]
  exact hf _ _ _ (block_order hij h (inv_mem hs)) (by simpa using hji)

lemma avgI_adjoint (l r : Fin n) (h f : P n → ℝ) :
    ∑ x, h x * avgI l r f x = ∑ x, avgI l r h x * f x := by
  simp only [avgI, ← mul_div_assoc, div_mul_eq_mul_div, mul_sum, sum_mul, ← sum_div]
  congr 1
  rw [sum_comm, sum_comm (s := univ) (t := block l r)]
  refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) (fun _ hs => inv_mem hs)
    (fun _ hs => inv_mem hs) (by intros; simp) (by intros; simp) ?_
  intro s _
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ ?_
  intro x
  simp

lemma avgI_total (l r : Fin n) (f : P n → ℝ) :
    ∑ x, avgI l r f x = ∑ x, f x := by
  simpa only [avgI_const, one_mul] using avgI_adjoint l r (fun _ => 1) f

end JLL
