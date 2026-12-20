import CarrierCost

/-! Finite-partition uniform integrability bound. At every finite
stage the density is piecewise constant. The functions w and f
are respectively the reference masses and density values. -/

namespace Carrier
open Real Finset

theorem ent_floor (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x*log x + 1 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp
  · have h' := mul_le_mul_of_nonneg_left (log_floor h) hx
    rw [mul_sub, mul_one, mul_one_div, div_self h.ne'] at h'
    linarith

theorem ent_point {x R : ℝ} (hx : 0 ≤ x) (hr : 1 < R) :
    x ≤ R + (x*log x + 1) / log R := by
  have hlog := Real.log_pos hr
  rcases le_or_gt x R with h|h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (ent_floor x hx) hlog.le))
  · apply le_trans _ (le_add_of_nonneg_left (by linarith : 0 ≤ R))
    · rw [le_div_iff₀ hlog]
      have hle := Real.log_le_log (show 0 < R by linarith) h.le
      linarith [mul_le_mul_of_nonneg_left hle hx]

variable {ι : Type*}

theorem event_bound (s t : Finset ι) (w f : ι → ℝ) (sub : t ⊆ s)
    (wpos : ∀ i ∈ s, 0 ≤ w i) (fpos : ∀ i ∈ s, 0 ≤ f i)
    (norm : ∑ i ∈ s, w i = 1) (M : ℝ)
    (ent : ∑ i ∈ s, w i * (f i * log (f i)) ≤ M)
    (R : ℝ) (hr : 1 < R) :
    ∑ i ∈ t, w i * f i ≤ R * (∑ i ∈ t, w i) + (M+1)/log R := by
  let g := fun i => w i * (f i * log (f i) + 1)
  have hg : ∀ i ∈ s, 0 ≤ g i :=
    fun i hi => mul_nonneg (wpos i hi) (ent_floor _ (fpos i hi))
  have small : ∑ i ∈ t, g i ≤ M+1 := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hg i hi)).trans
    simp only [g, mul_add, mul_one, sum_add_distrib, norm]
    linarith

  have bound : ∑ i ∈ t, w i * f i ≤ ∑ i ∈ t, (R*w i + g i/log R) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (ent_point (fpos i (sub hi)) hr) (wpos i (sub hi))
    apply h.trans_eq
    unfold g
    ring
  simp only [sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at bound
  rw [← div_eq_mul_inv] at bound
  exact bound.trans (add_le_add le_rfl (div_le_div_of_nonneg_right small (log_pos hr).le))

#print axioms ent_floor
#print axioms ent_point
#print axioms event_bound

end Carrier
