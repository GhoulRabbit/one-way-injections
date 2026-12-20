import CarrierStep

/-! Counting behind the zero-block tests. All cardinalities are in a
finite uniform probability space. Only independence at the same
cut enters the second hypothesis of signal_bound. -/
namespace Marks
open Finset
variable {α : Type*} [DecidableEq α]
variable (univSet : Finset α) (I : Finset ℕ) (hit bad : ℕ → Finset α)

def missed := univSet \ I.biUnion hit

def failed := univSet \ I.biUnion (fun i => hit i \ bad i)

theorem fail_cover :
    failed univSet I hit bad ⊆
      missed univSet I hit ∪ I.biUnion (fun i => hit i ∩ bad i) := by
  intro x hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
  by_cases h : x ∈ I.biUnion hit
  · obtain ⟨i, hi, he⟩ := mem_biUnion.mp h
    have hb : x ∈ bad i := by
      by_contra hh
      exact hn (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨he,hh⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨he,hb⟩⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)

theorem fail_count :
    (failed univSet I hit bad).card ≤
      (missed univSet I hit).card + ∑ i ∈ I, (hit i ∩ bad i).card := by
  apply (card_le_card (fail_cover univSet I hit bad)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

theorem signal_bound (t e p : ℝ)
    (avoid : ((missed univSet I hit).card : ℝ) ≤ e * univSet.card)
    (independent : ∀ i ∈ I,
      ((hit i ∩ bad i).card : ℝ) ≤ p * (bad i).card)
    (rare : ∀ i ∈ I, ((bad i).card : ℝ) ≤ t * univSet.card)
    (hp : 0 ≤ p) :
    ((failed univSet I hit bad).card : ℝ) ≤
      (e + I.card*p*t) * univSet.card := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (fail_count univSet I hit bad)
  rw [Nat.cast_add, Nat.cast_sum] at h
  apply h.trans
  have hl : ∑ i ∈ I, ((hit i ∩ bad i).card : ℝ) ≤
      ∑ _i ∈ I, p * (t * univSet.card) :=
    sum_le_sum (fun i hi =>
      (independent i hi).trans (mul_le_mul_of_nonneg_left (rare i hi) hp))
  rw [sum_const, nsmul_eq_mul] at hl
  linarith


theorem zero_tests (p m t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (times : (I.card : ℝ) * p = m)
    (avoid : ((missed univSet I hit).card : ℝ) ≤ (1-p)^I.card * univSet.card)
    (independent : ∀ i ∈ I,
      ((hit i ∩ bad i).card : ℝ) ≤ p * (bad i).card)
    (rare : ∀ i ∈ I, ((bad i).card : ℝ) ≤ t * univSet.card) :
    ((failed univSet I hit bad).card : ℝ) ≤
      (Real.exp (-m) + m*t) * univSet.card := by
  have hh : (1-p)^I.card ≤ Real.exp (-m) := by
    have h : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h' := pow_le_pow_left₀ (sub_nonneg.mpr hp') h I.card
    rw [← Real.exp_nat_mul, mul_neg, times] at h'
    exact h'
  have ht := signal_bound univSet I hit bad t _ p
    (avoid.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))) independent rare hp
  rw [times] at ht
  exact ht

#print axioms fail_cover
#print axioms fail_count
#print axioms signal_bound
#print axioms zero_tests

end Marks
