import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The active step on a single carrier cell. The constructor other retains its label. -/
namespace Carrier
noncomputable section

inductive Tag
  | A
  | B
  | other (i : Nat)
  deriving DecidableEq

open Tag
def step (a : ℝ) (x : Tag) (u : ℝ) : Tag × ℝ :=
  match x with
  | A => if u < a then (B, u / (1 + a)) else (A, (u - a) / (1 - a))
  | B => (B, (u + a) / (1 + a))
  | other i => (other i, u)
def read (a : ℝ) (y : Tag) (v : ℝ) : Tag × ℝ :=
  match y with
  | A => (A, v * (1 - a) + a)
  | B => if v < a / (1 + a) then (A, v * (1 + a)) else (B, v * (1 + a) - a)
  | other i => (other i, v)

abbrev unit (u : ℝ) : Prop := 0 ≤ u ∧ u < 1
variable {a u : ℝ}

theorem step_range (ha : 0 < a) (ha' : a < 1) (x : Tag)
    (hu : unit u) : unit (step a x u).2 := by
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  rcases hu with ⟨h0,h1⟩
  cases x with
  | other => exact ⟨h0,h1⟩
  | B =>
    change unit ((u+a)/(1+a))
    exact ⟨div_nonneg (by linarith) hp.le, (div_lt_iff₀ hp).2 (by linarith)⟩
  | A =>
    by_cases h : u < a
    · rw [step, if_pos h]
      exact ⟨div_nonneg h0 hp.le, (div_lt_iff₀ hp).2 (by linarith)⟩
    · rw [step, if_neg h]
      exact ⟨div_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hm.le,
        (div_lt_iff₀ hm).2 (by linarith)⟩

theorem read_step (ha : 0 < a) (ha' : a < 1) (x : Tag) (hu : 0 ≤ u) :
    read a (step a x u).1 (step a x u).2 = (x, u) := by
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  cases x with
  | other => rfl
  | B =>
    have h : ¬(u+a)/(1+a) < a/(1+a) := by
      rw [div_lt_div_iff_of_pos_right hp]
      linarith
    simp [step, read, h, hp.ne']
  | A =>
    by_cases h : u < a
    · have h' := (div_lt_div_iff_of_pos_right hp).mpr h
      simp [step, read, h, h', hp.ne']
    · simp [step, read, h, hm.ne']

#print axioms step_range
#print axioms read_step

end
end Carrier
