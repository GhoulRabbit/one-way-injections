import CarrierStep

/-! Finite adaptive prediction. Each test sees a fresh Bernoulli event of
probability beta. A mix allows uncovered positions and arbitrary further
observations before, between, or after the tests. -/

namespace Carrier
noncomputable section

inductive Experiment
  | stop
  | mix (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) (left right : Experiment)
  | test (guess : Bool) (yes no : Experiment)

open Experiment

def reach (b : ℝ) : Experiment → ℕ → ℝ
  | stop, 0 => 1
  | stop, _+1 => 0
  | mix r _ t u, m => r * reach b t m + (1-r)*reach b u m
  | test _ _ _, 0 => 1
  | test true t _, m+1 => b * reach b t m
  | test false _ u, m+1 => (1-b) * reach b u m

variable {b : ℝ}

theorem adaptive (hb : 0 ≤ b) (hs : b ≤ 1/2) (t : Experiment) (m : ℕ) :
    reach b t m ≤ (1-b)^m := by
  have h1 : 0 ≤ 1-b := by linarith
  induction t generalizing m with
  | stop =>
    cases m with
    | zero => simp [reach]
    | succ m => exact pow_nonneg h1 _
  | mix r h t u ih iu =>
    rw [reach]
    linarith [mul_le_mul_of_nonneg_left (ih m) h.1,
      mul_le_mul_of_nonneg_left (iu m) (sub_nonneg.mpr h.2)]
  | test guess t u ih iu =>
    cases m with
    | zero => simp [reach]
    | succ m =>
      rw [pow_succ']
      cases guess with
      | false =>
        rw [reach]
        exact mul_le_mul_of_nonneg_left (iu m) h1
      | true =>
        rw [reach]
        exact (mul_le_mul_of_nonneg_left (ih m) hb).trans
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1 m))

open Real

theorem exponential (hb : 0 ≤ b) (hs : b ≤ 1/2) (t : Experiment) (m : ℕ)
    (hm : (m : ℝ) * b = 64) : reach b t m ≤ exp (-64) := by
  apply (adaptive hb hs t m).trans
  have h : 1-b ≤ exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  have he := pow_le_pow_left₀ (show 0 ≤ 1-b by linarith) h m
  rw [← Real.exp_nat_mul, mul_neg, hm] at he
  exact he

theorem prediction_bound (hb : 0 ≤ b) (hs : b ≤ 1/2) (t : Experiment)
    (m : ℕ) (hm : (m : ℝ) * b = 64) (hm' : (2048 : ℝ) ≤ 2*m) :
    16/(2*m : ℝ) + 8/100 + reach b t m < 1/10 := by
  have h1 : 16/(2*m : ℝ) ≤ 1/128 :=
    (div_le_iff₀ (show (0 : ℝ) < 2*m by linarith)).mpr (by linarith)
  have h2 : exp (-64) ≤ 1/1089 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (64 : ℝ) = 32+32 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 32]
  linarith [exponential hb hs t m hm]

#print axioms adaptive
#print axioms exponential
#print axioms prediction_bound

end
end Carrier
