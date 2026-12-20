import CarrierStep

namespace Carrier
noncomputable section
open Tag
variable {a v : ℝ}

theorem read_range (ha : 0 < a) (ha' : a < 1) (y : Tag) (hv : unit v) :
    unit (read a y v).2 := by
  rcases hv with ⟨h0,h1⟩
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  cases y with
  | other => exact ⟨h0,h1⟩
  | A =>
    change unit (v*(1-a)+a)
    constructor
    · exact add_nonneg (mul_nonneg h0 hm.le) ha.le
    · linarith [mul_lt_mul_of_pos_right h1 hm]
  | B =>
    by_cases h : v < a/(1+a)
    · rw [read, if_pos h]
      exact ⟨mul_nonneg h0 hp.le, lt_trans ((lt_div_iff₀ hp).mp h) ha'⟩
    · rw [read, if_neg h]
      change unit (v*(1+a)-a)
      exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mp (le_of_not_gt h)),
        by linarith [mul_lt_mul_of_pos_right h1 hp]⟩

theorem step_read (ha : 0 < a) (ha' : a < 1) (y : Tag) (hv : 0 ≤ v) :
    step a (read a y v).1 (read a y v).2 = (y, v) := by
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  cases y with
  | other => rfl
  | A =>
    have h : ¬v*(1-a)+a < a := by linarith [mul_nonneg hv hm.le]
    simp [step, read, h, hm.ne']
  | B =>
    by_cases h : v < a/(1+a)
    · have hh := (lt_div_iff₀ hp).mp h
      simp [step, read, h, hh, hp.ne']
    · simp [step, read, h, hp.ne']

theorem read_test_iff (a v : ℝ) :
    (read a B v).1 = A ↔ v < a / (1 + a) := by
  by_cases h : v < a/(1+a) <;> simp [read, h]

theorem dyadic (b : ℝ) (h : b < 1) :
    (b/(1-b)) / (1+b/(1-b)) = b := by
  have hn : (1-b) ≠ 0 := by linarith
  have h1 : 1 + b/(1-b) = 1/(1-b) := by field_simp
  rw [h1, div_div_div_cancel_right₀ hn]
  simp

#print axioms read_range
#print axioms step_read
#print axioms read_test_iff
#print axioms dyadic

end
end Carrier
