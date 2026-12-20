import CarrierStep

/-! Finite Kraft accounting. The programs are indexed by natural numbers,
and the integer described by program i is size i. Only a sufficiently long
description output that predates a release can incur a charge at that release. -/
namespace Carrier
open Finset

def touched (b e t : ℕ) (size date : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun i => b ≤ date i ∧ date i < e ∧ t < size i

def fresh (b e : ℕ) (date : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun i => b ≤ date i ∧ date i < e

theorem all_repeats (b e t : ℕ) (size date : ℕ → ℕ) (s : Finset ℕ)
    (reserve : ∀ i ∈ s, date i < b → size i ≤ t) :
    (s.filter fun i => date i < e ∧ t < size i) = touched b e t size date s := by
  ext i
  simp only [mem_filter, touched]
  constructor
  · rintro ⟨hi, he, ht⟩
    exact ⟨hi, le_of_not_gt (fun h => not_lt_of_ge (reserve i hi h) ht), he, ht⟩
  · rintro ⟨hi, _, he, ht⟩
    exact ⟨hi, he, ht⟩

variable {s : Finset ℕ} {w : ℕ → ℝ} {size date : ℕ → ℕ}

theorem repeated_budget (events : Finset ℕ) (start finish address : ℕ → ℕ) (d : ℕ → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ w i) (budget : ∑ i ∈ s, w i ≤ 1)
    (reserve : ∀ j ∈ events, ∀ i ∈ s, date i < start j → size i ≤ address j)
    (charge : ∀ j ∈ events, ∑ i ∈ fresh (start j) (finish j) date s, w i ≤ d j) :
    (∑ i ∈ s, w i) +
      (∑ j ∈ events, ∑ i ∈ s.filter
         (fun i => date i < finish j ∧ address j < size i), w i) ≤
      1 + ∑ j ∈ events, d j := by
  apply add_le_add budget
  apply sum_le_sum
  intro j hj
  rw [all_repeats _ _ _ _ _ _ (reserve j hj)]
  apply le_trans _ (charge j hj)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi, hb, he, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hb, he⟩
  · exact fun i hi _ => positive i (mem_filter.mp hi).1

theorem discard_bound (events : Finset ℕ) (start finish : ℕ → ℕ) (d : ℝ)
    (positive : ∀ i ∈ s, 0 ≤ w i) (budget : ∑ i ∈ s, w i ≤ 1)
    (ordered : ∀ j ∈ events, ∀ k ∈ events, j < k → finish j ≤ start k)
    (high : ∀ j ∈ events, d < ∑ i ∈ fresh (start j) (finish j) date s, w i) :
    (events.card : ℝ) * d ≤ 1 := by
  let f := fun j => fresh (start j) (finish j) date s
  have hd : Set.PairwiseDisjoint (↑events) f := by
    intro j hj k hk h
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨_, bh, eh⟩ := mem_filter.mp hi
    obtain ⟨_, bk, ek⟩ := mem_filter.mp hi'
    rcases lt_or_gt_of_ne h with h'|h'
    · exact not_lt_of_ge (ordered j hj k hk h') (lt_of_le_of_lt bk eh)
    · exact not_lt_of_ge (ordered k hk j hj h') (lt_of_le_of_lt bh ek)
  have hsub : events.biUnion f ⊆ s := by
    intro i hi
    obtain ⟨j, _, hij⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hij).1
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := w) (fun i hi _ => positive i hi)
  rw [sum_biUnion hd] at hsum
  have hlow := sum_le_sum (s := events) (fun j hj => le_of_lt (high j hj))
  rw [sum_const, nsmul_eq_mul] at hlow
  exact hlow.trans (hsum.trans budget)

#print axioms all_repeats
#print axioms repeated_budget
#print axioms discard_bound

end Carrier
