import JLL.WindowSim
import JLL.BufferSpec

/-!
## A pattern of size independent of the middle

In each end band lay out `b` rows of length `b`. In row `k` reserve
the first `b - (k + 1)` slots. A left slot carries `k+1`, its reflected
right slot carries `k`. The other sites of these bands are immaterial.
-/

namespace JLL.Window
open Finset

variable {n b L : ℕ} {i j : Fin n}

def row (b L : ℕ) (i : Fin n) := (i.val - L) / b

def slots (n b L : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => L ≤ i.val ∧ i.val < L + b*b ∧
    (i.val - L) % b < b - (row b L i + 1))

lemma mem_slots : i ∈ slots n b L ↔ L ≤ i.val ∧ i.val < L + b*b ∧
    (i.val - L) % b < b - (row b L i + 1) := by simp [slots]

def reflected (n b L : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n => i.rev ∈ slots n b L)

lemma mem_reflected : i ∈ reflected n b L ↔ i.rev ∈ slots n b L := by simp [reflected]

lemma reflected_band (h : i ∈ reflected n b L) :
    n ≤ i.val + (L + b*b) ∧ i.val + L < n := by
  have hh := mem_slots.mp (mem_reflected.mp h)
  rw [Fin.val_rev] at hh
  omega

lemma slot_count (hn : 2 * (L + b*b) < n) (k : ℕ) (hk : k + 1 < b) :
    ((slots n b L).filter (fun i => row b L i = k)).card = b - (k + 1) := by
  conv_rhs => rw [← card_range (b - (k + 1))]
  apply card_bij (fun i _ => (i.val - L) % b)
  · intro i hi
    obtain ⟨hi', hk'⟩ := mem_filter.mp hi
    rw [← hk']
    exact mem_range.mpr (mem_slots.mp hi').2.2
  · intro i hi j hj h
    obtain ⟨hi, hei⟩ := mem_filter.mp hi
    obtain ⟨hj, hej⟩ := mem_filter.mp hj
    have hil := (mem_slots.mp hi).1
    have hjl := (mem_slots.mp hj).1
    have h₁ := Nat.div_add_mod (i.val - L) b
    have h₂ := Nat.div_add_mod (j.val - L) b
    unfold row at hei hej
    rw [hei] at h₁
    rw [hej] at h₂
    exact Fin.ext (by omega)
  · intro a ha
    have ha' := mem_range.mp ha
    have ha'' : a < b := by omega
    have hq : b * k + a < b * b := by
      have hm := Nat.mul_le_mul_left b hk.le
      rw [Nat.mul_succ] at hm
      omega
    let i : Fin n := ⟨L + (b * k + a), by omega⟩
    have hi : i.val - L = b * k + a := Nat.add_sub_cancel_left _ _
    have hm : (i.val - L) % b = a := by rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt ha'']
    have he : row b L i = k := by
      rw [row, hi, add_comm, Nat.add_mul_div_left _ _ (show 0 < b by omega),
        Nat.div_eq_of_lt ha'', zero_add]
    refine ⟨i, mem_filter.mpr ⟨mem_slots.mpr ?_, he⟩, hm⟩
    rw [hm, he]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq _, ha'⟩

lemma reflected_count (hn : 2 * (L + b*b) < n) (k : ℕ) (hk : k + 1 < b) :
    ((reflected n b L).filter (fun i => row b L i.rev = k)).card = b - (k + 1) := by
  rw [← slot_count hn k hk]
  refine card_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ ?_ ?_
  · intro i hi; simpa only [mem_filter, mem_reflected] using hi
  · intro i hi; simpa only [mem_filter, mem_reflected, Fin.rev_rev] using hi
  · exact fun _ _ => Fin.rev_rev _
  · exact fun _ _ => Fin.rev_rev _

/-- A single, fixed end pattern works for every possible middle. -/
theorem buffered (hb : 2 ≤ b) (hn : 2 * (L + b*b) < n) : BufferSpec n b L := by
  let p (i : Fin n) := if i ∈ slots n b L then row b L i + 1 else
    if i ∈ reflected n b L then row b L i.rev else 0
  have hb' (i : Fin n) (h : i ∈ slots n b L) : row b L i + 1 < b := by
    have := (mem_slots.mp h).2.2
    omega
  have hsep (i : Fin n) (hi : i ∈ reflected n b L) : i ∉ slots n b L := by
    intro hs
    have := reflected_band hi
    have := mem_slots.mp hs
    omega
  refine ⟨p, ?_, fun x => raise (reflected n b L) (lower (slots n b L) x), ?_, ?_⟩
  · intro i
    unfold p
    split_ifs with hi hj
    · exact hb' _ hi
    · have := hb' _ (mem_reflected.mp hj)
      omega
    omega
  · intro x i hlo hhi
    have h₁ : i ∉ slots n b L := fun hi => not_le.mpr (mem_slots.mp hi).2.1 hlo
    have h₂ : i ∉ reflected n b L := fun hi => not_le.mpr hhi (reflected_band hi).1
    simp only [raise, if_neg h₂, lower, if_neg h₁]
  · intro u x hu hp h
    have hleft (i : Fin n) (hi : i ∈ slots n b L) : u i = row b L i + 1 := by
      obtain ⟨h₀, h₁, _⟩ := mem_slots.mp hi
      rw [hp i (.inl ⟨h₀, h₁⟩)]
      exact if_pos hi
    have hright (i : Fin n) (hi : i ∈ reflected n b L) : u i = row b L i.rev := by
      rw [hp i (.inr (reflected_band hi))]
      simp only [p, if_neg (hsep i hi), if_pos hi]
    refine simulate (L := slots n b L) (R := reflected n b L) ?_ ?_ hu ?_ ?_ ?_ ?_ h
    · intro i hi j hj
      exact (mem_slots.mp hi).2.1.trans_le (mem_filter.mp hj).2.1
    · intro i hi j hj
      have hj' := reflected_band hj
      rcases mem_union.mp hi with h₁ | h₂
      · have := mem_slots.mp h₁; omega
      · have := (mem_filter.mp h₂).2; omega
    · intro i hi; rw [hleft i hi]; omega
    · intro i hi; rw [hright i hi]; exact hb' _ (mem_reflected.mp hi)
    · intro k hk
      rw [← slot_count hn k hk]
      congr 1
      apply filter_congr
      intro i hi
      rw [hleft i hi, Nat.add_right_cancel_iff]
    · intro k hk
      rw [← reflected_count hn k hk]
      congr 1
      apply filter_congr
      intro i hi
      rw [hright i hi]

end JLL.Window
