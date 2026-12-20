import CarrierStep
import Mathlib.Data.Fintype.Option

/-! Visible letters at a fixed cut. Indices are in opening order.
    An unused slot may be given the identity rule. -/

namespace Carrier
open Tag
abbrev Track := ℕ → Tag
abbrev Rule := ℕ → Track → Tag → Tag

def Causal (g : Rule) : Prop :=
  ∀ i x x' t, (∀ j < i, x j = x' j) → g i x t = g i x' t

structure Compatible (p : Finset ℕ) (g : Rule) (b x y : Track) : Prop where
  complete : ∀ i ∉ p, x i = g i x (y i)
  active : ∀ i ∈ p, x i ≠ y i →
    x i = A ∧ y i = b i ∧ ∀ j ∈ p, j < i → x j ≠ A

variable {p : Finset ℕ} {g : Rule} {b x y : Track}

theorem first_only {z : Track} (hy : Compatible p g b x y) (hz : Compatible p g b x z)
    {i j : ℕ} (hi : i ∈ p) (hj : j ∈ p)
    (di : x i ≠ y i) (dj : x j ≠ z j) : i = j := by
  obtain ⟨ai, _, gi⟩ := hy.active i hi di
  obtain ⟨aj, _, gj⟩ := hz.active j hj dj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (gj i hi h ai)
  · exact h
  · exact False.elim (gi j hj h aj)

def Changed (p : Finset ℕ) (x y : Track) : Prop :=
  ∃ i : ↥p, x i ≠ y i

noncomputable def mark (p : Finset ℕ) (x y : Track) : Option ↥p := by
  classical
  exact if h : Changed p x y then some h.choose else none

theorem mark_spec (hy : Compatible p g b x y) (i : ↥p) :
    mark p x y = some i ↔ x i ≠ y i := by
  classical
  by_cases h : Changed p x y
  · have d : x h.choose ≠ y h.choose := h.choose_spec
    rw [mark, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact d
    · intro hd
      exact Subtype.ext (first_only hy hy h.choose.property i.property d hd)
  · rw [mark, dif_neg h]
    exact iff_of_false (by simp) (fun d => h ⟨i,d⟩)

theorem reverse_unique {z : Track} (hg : Causal g)
    (hx : Compatible p g b x y) (hz : Compatible p g b z y)
    (h : mark p x y = mark p z y) : x = z := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i ∈ p
    · have he : x i ≠ y i ↔ z i ≠ y i := by
        rw [← show mark p x y = some ⟨i,hi⟩ ↔ x i ≠ y i from mark_spec hx ⟨i,hi⟩,
            ← show mark p z y = some ⟨i,hi⟩ ↔ z i ≠ y i from mark_spec hz ⟨i,hi⟩, h]
      by_cases d : x i ≠ y i
      · exact (hx.active i hi d).1.trans (hz.active i hi (he.mp d)).1.symm
      · exact (not_ne_iff.mp d).trans (not_ne_iff.mp (mt he.mpr d)).symm
    · rw [hx.complete i hi, hz.complete i hi]
      exact hg i x z _ ih

theorem reverse_count (hg : Causal g)
    (s : Finset Track) (hs : ∀ x ∈ s, Compatible p g b x y) :
    s.card ≤ p.card + 1 := by
  have hin : Function.Injective (fun x : ↥s => mark p x y) := by
    intro x z h
    exact Subtype.ext (reverse_unique hg (hs x x.property) (hs z z.property) h)
  simpa only [Fintype.card_option, Fintype.card_coe] using
    Fintype.card_le_of_injective _ hin

theorem forward_pending_agree {z : Track}
    (hy : Compatible p g b x y) (hz : Compatible p g b x z)
    (h : Changed p x y ↔ Changed p x z) :
    ∀ i ∈ p, y i = z i := by
  intro i hi
  have hd : x i ≠ y i ↔ x i ≠ z i := by
    constructor
    · intro d
      obtain ⟨j, dj⟩ := h.mp ⟨⟨i,hi⟩,d⟩
      rw [first_only hy hz hi j.property d dj]
      exact dj
    · intro d
      obtain ⟨j, dj⟩ := h.mpr ⟨⟨i,hi⟩,d⟩
      rw [first_only hz hy hi j.property d dj]
      exact dj
  by_cases d : x i ≠ y i
  · exact (hy.active i hi d).2.1.trans (hz.active i hi (hd.mp d)).2.1.symm
  · exact (not_ne_iff.mp d).symm.trans (not_ne_iff.mp (mt hd.mpr d))

theorem forward_count (s : Finset Track)
    (hs : ∀ y ∈ s, Compatible p g b x y)
    (fixed : ∀ y ∈ s, ∀ z ∈ s, ∀ i ∉ p, y i = z i) :
    s.card ≤ 2 := by
  classical
  have hin : Function.Injective (fun y : ↥s => decide (Changed p x y)) := by
    intro y z h
    have hh : Changed p x y ↔ Changed p x z := by
      have hb : decide (Changed p x y) = decide (Changed p x z) := h
      constructor
      · intro d
        exact of_decide_eq_true (hb.symm.trans (decide_eq_true d))
      · intro d
        exact of_decide_eq_true (hb.trans (decide_eq_true d))
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ p
    · exact forward_pending_agree (hs y y.property) (hs z z.property) hh i hi
    · exact fixed y y.property z z.property i hi
  simpa using Fintype.card_le_of_injective _ hin

#print axioms mark_spec
#print axioms reverse_unique
#print axioms forward_pending_agree
#print axioms first_only
#print axioms reverse_count
#print axioms forward_count
end Carrier
