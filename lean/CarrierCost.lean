import CarrierStep

namespace Carrier

open Real
variable {a p : ℝ}

theorem log_floor {z : ℝ} (hz : 0 < z) : 1 - 1/z ≤ log z := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)
  rw [one_div, Real.log_inv] at h
  rw [one_div]
  linarith

theorem direct_cost (ha : 0 ≤ a) (ha' : a < 1) (hp : 0 ≤ p) :
    p * ((1-a)*log (1-a) + (1+a)*log (1+a)) ≤ 2*p*a^2 := by
  have h : 0 < 1-a := by linarith
  have h' : 0 < 1+a := by linarith
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
  have v := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h') h'.le
  rw [show 2*p*a^2 = p*(2*a^2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

theorem inverse_cost (ha : a ≤ 1/2) (ha' : 0 ≤ a) (hp : 0 ≤ p) :
    -p*log (1-a^2) ≤ 3*p*a^2 := by
  have ha2 : a^2 ≤ 1/4 := by nlinarith
  have ha0 : 0 < 1-a^2 := by linarith
  have h := log_floor ha0
  have h' : 1/(1-a^2) ≤ 1 + 3*a^2 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 2 - 3*a^2 by linarith)]
  rw [neg_mul, ← mul_neg, show 3*p*a^2 = p*(3*a^2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hp

theorem log_error (a : ℝ) (ha : -(1/2) ≤ a) :
    |log (1+a) - a| ≤ 2*a^2 := by
  have ha0 : 0 < 1+a := by linarith
  have h := log_floor ha0
  have h' : 1/(1+a) ≤ 1-a+2*a^2 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1+2*a by linarith)]
  have h'' := Real.log_le_sub_one_of_pos ha0
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg a]⟩

theorem log_change (ha : 0 ≤ a) :
    |log (1+a) - (-a)| ≤ 3*a := by
  have h := Real.log_nonneg (show 1 ≤ 1+a by linarith)
  have h' := Real.log_le_sub_one_of_pos (show 0 < 1+a by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms log_floor
#print axioms direct_cost
#print axioms inverse_cost
#print axioms log_error
#print axioms log_change

end Carrier
