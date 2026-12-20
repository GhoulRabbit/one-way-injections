import CarrierStep

/-! Intervals meeting a cell. The endpoints can meet exactly. -/

namespace Carrier
open Finset
variable {ι : Type*} {a b d : ℝ}

theorem separate (s : Finset ι) (left : ι → ℝ) (hd : 0 < d) (hab : a ≤ b)
    (bounded : ∀ i ∈ s, a ≤ left i ∧ left i + d ≤ b)
    (gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      left i + d ≤ left j ∨ left j + d ≤ left i) :
    (s.card : ℝ) * d ≤ b-a := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hn
    · rw [he]
      simpa using sub_nonneg.mpr hab
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image left hn
    have ins : ∀ j ∈ s.erase i, j ∈ s := fun _ hj => (mem_erase.mp hj).2
    have hb : ∀ j ∈ s.erase i, left i + d ≤ left j ∧ left j + d ≤ b := by
      intro j hj
      have hs := ins j hj
      have hh := gap i hi j hs (mem_erase.mp hj).1.symm
      refine ⟨?_, (bounded j hs).2⟩
      rcases hh with h|h
      · exact h
      · linarith [hmin j hs]
    have hr := ih (s.erase i) (erase_ssubset hi) (bounded i hi).2 hb
      (fun j hj k hk => gap j (ins j hj) k (ins k hk))
    rw [← card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
    linarith [(bounded i hi).1]

theorem cell_packing (s : Finset ι) (l r : ι → ℝ) (hd : 0 < d) (hab : a ≤ b)
    (lengths : ∀ i ∈ s, l i + d ≤ r i)
    (meet : ∀ i ∈ s, a ≤ r i ∧ l i ≤ b)
    (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (s.card : ℝ) * d ≤ b-a+2*d := by
  let f : ι → ℝ := fun i => max (l i) (a-d)
  have ends : ∀ i ∈ s, f i + d ≤ r i := by
    intro i hi
    rw [← le_sub_iff_add_le]
    exact max_le (le_sub_iff_add_le.mpr (lengths i hi))
      (sub_le_sub_right (meet i hi).1 _)
  have bounds : ∀ i ∈ s, a-d ≤ f i ∧ f i + d ≤ b+d :=
    fun i hi => ⟨le_max_right _ _, add_le_add
      (max_le (meet i hi).2 (by linarith)) le_rfl⟩

  have gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i + d ≤ f j ∨ f j + d ≤ f i := by
    intro i hi j hj h
    rcases disjoint i hi j hj h with h'|h'
    · exact Or.inl ((ends i hi).trans (h'.trans (le_max_left _ _)))
    · exact Or.inr ((ends j hj).trans (h'.trans (le_max_left _ _)))
  linarith [separate s f hd (by linarith) bounds gap]

theorem list_length (s : Finset ι) (l r : ι → ℝ) (hd : 0 < d) (hab : a ≤ b)
    (lengths : ∀ i ∈ s, l i + d ≤ r i)
    (meet : ∀ i ∈ s, a ≤ r i ∧ l i ≤ b)
    (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (H : ℕ) (scale : b-a ≤ H*d) :
    s.card ≤ H+2 := by
  have h := cell_packing s l r hd hab lengths meet disjoint
  have h' : (s.card : ℝ) ≤ H+2 :=
    le_of_mul_le_mul_right (by linarith) hd
  exact_mod_cast h'

#print axioms separate
#print axioms cell_packing
#print axioms list_length
end Carrier
