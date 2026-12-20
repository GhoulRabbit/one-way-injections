import CarrierCost

namespace Carrier
noncomputable section
open Real Tag Finset

def linear (a : ℝ) : Tag → ℝ
  | A => -a
  | B => a
  | other _ => 0

def slope (a : ℝ) : Tag → ℝ
  | A => 1-a
  | B => 1+a
  | other _ => 1

def allowance (a : ℝ) (x y : Tag) :=
  (match x with
   | A | B => 2*a^2
   | other _ => 0) + (if x = y then 0 else 3*a)

theorem log_linear {a : ℝ} (ha : 0 ≤ a) (hl : a ≤ 1/2) (x : Tag) (u : ℝ) :
    |log (slope a (step a x u).1) - linear a x| ≤
      allowance a x (step a x u).1 := by
  cases x with
  | other => simp [slope, step, linear, allowance]
  | B => simpa [step, slope, linear, allowance] using log_error a (by linarith)
  | A =>
    by_cases h : u < a
    · simp only [step, h, if_true, slope, linear, allowance]
      simpa using (log_change ha).trans
        (le_add_of_nonneg_left (by linarith [sq_nonneg a] : 0 ≤ 2*a^2))
    · simpa [step, h, slope, linear, allowance, sub_eq_add_neg] using
        log_error (-a) (by linarith)

theorem running {ι : Type*} (s : Finset ι)
    (r D e : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i)
    (h : ∀ i ∈ s, |log (r i) - D i| ≤ e i) :
    |log (∏ i ∈ s, r i)| ≤ |∑ i ∈ s, D i| + ∑ i ∈ s, e i := by
  rw [Real.log_prod s r (fun i hi => (hr i hi).ne')]
  have h' := (abs_sum_le_sum_abs (fun i => log (r i)-D i) s).trans (sum_le_sum h)
  rw [sum_sub_distrib] at h'
  have hadd := abs_add_le (∑ i ∈ s, D i) ((∑ i ∈ s, log (r i)) - (∑ i ∈ s, D i))
  rw [add_comm (∑ i ∈ s, D i), sub_add_cancel] at hadd
  exact hadd.trans (add_le_add le_rfl h')


theorem outstanding {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hs : s ⊆ t) (D a : ι → ℝ)
    (hd : ∀ i ∈ t \ s, |D i| ≤ a i) :
    |(∑ i ∈ t, D i) - (∑ i ∈ s, D i)| ≤ ∑ i ∈ t \ s, a i := by
  rw [← sum_sdiff_eq_sub hs]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hd)

#print axioms log_linear
#print axioms running
#print axioms outstanding
end
end Carrier
