import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeeYang6920

private theorem affine_slope_bound (a b : ℂ) {radius : ℝ}
    (h : ∀ z : ℂ, ‖z‖ < radius → a + b * z ≠ 0) :
    radius * ‖b‖ ≤ ‖a‖ := by
  by_cases hb : b = 0
  · simp [hb]
  · by_contra hnot
    have hlt : ‖a‖ < radius * ‖b‖ := lt_of_not_ge hnot
    have hbNorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hroot : ‖-a / b‖ < radius := by
      rw [Complex.norm_div, norm_neg]
      exact (div_lt_iff₀ hbNorm).2 hlt
    have heq : b * (-a / b) = -a := by
      calc
        b * (-a / b) = (-a / b) * b := mul_comm _ _
        _ = -a := div_mul_cancel₀ _ hb
    exact (h _ hroot) (by rw [heq, add_neg_cancel])

private theorem affine_slope_bound_closed (a b c d : ℂ) {r s : ℝ}
    (hr : 0 < r)
    (h : ∀ x : ℂ, ‖x‖ < r → ∀ y : ℂ, ‖y‖ < s →
      a + b * x + (c + d * x) * y ≠ 0)
    {x : ℂ} (hx : ‖x‖ ≤ r) :
    s * ‖c + d * x‖ ≤ ‖a + b * x‖ := by
  have hleft : Continuous (fun z : ℂ => s * ‖c + d * z‖) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)).norm
  have hright : Continuous (fun z : ℂ => ‖a + b * z‖) :=
    (continuous_const.add (continuous_const.mul continuous_id)).norm
  have hxClosure : x ∈ closure (Metric.ball (0 : ℂ) r) := by
    rw [closure_ball 0 hr.ne']
    exact mem_closedBall_zero_iff.mpr hx
  exact le_on_closure
    (fun z hz => affine_slope_bound (a + b * z) (c + d * z)
      (h z (mem_ball_zero_iff.mp hz)))
    hleft.continuousOn hright.continuousOn hxClosure

private theorem norm_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
  ring

private theorem square_bound_at_opposite_points (a b c d : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x : ℂ, ‖x‖ < r → ∀ y : ℂ, ‖y‖ < s →
      a + b * x + (c + d * x) * y ≠ 0) :
    s ^ 2 * (‖c‖ ^ 2 + r ^ 2 * ‖d‖ ^ 2) ≤ ‖a‖ ^ 2 + r ^ 2 * ‖b‖ ^ 2 := by
  have hrNorm : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.le
  have hp : s * ‖c + d * (r : ℂ)‖ ≤ ‖a + b * (r : ℂ)‖ :=
    affine_slope_bound_closed a b c d hr h hrNorm.le
  have hm : s * ‖c - d * (r : ℂ)‖ ≤ ‖a - b * (r : ℂ)‖ := by
    have hneg : ‖-(r : ℂ)‖ ≤ r := by
      simpa only [norm_neg, hrNorm] using le_refl r
    simpa only [mul_neg, sub_eq_add_neg] using
      (affine_slope_bound_closed a b c d hr h hneg)
  have hpSq := (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).2 hp
  have hmSq := (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).2 hm
  rw [mul_pow] at hpSq hmSq
  have hadd :
      s ^ 2 * (‖c + d * (r : ℂ)‖ ^ 2 + ‖c - d * (r : ℂ)‖ ^ 2) ≤
        ‖a + b * (r : ℂ)‖ ^ 2 + ‖a - b * (r : ℂ)‖ ^ 2 := by
    rw [mul_add]
    exact add_le_add hpSq hmSq
  rw [norm_parallelogram c (d * (r : ℂ)), norm_parallelogram a (b * (r : ℂ))] at hadd
  simp only [Complex.norm_mul, hrNorm, mul_pow] at hadd
  nlinarith only [hadd]

/-- In a zero-free bilinear expression on a bidisk, the product of the two radii
bounds the top coefficient relative to the value at the origin. -/
theorem bivariate_coefficient_bound (a b c d : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x : ℂ, ‖x‖ < r → ∀ y : ℂ, ‖y‖ < s →
      a + b * x + (c + d * x) * y ≠ 0) :
    r * s * ‖d‖ ≤ ‖a‖ := by
  have hx := square_bound_at_opposite_points a b c d hr hs h
  have hy := square_bound_at_opposite_points a c b d hs hr (fun y hy x hx => by
    have heq : a + c * y + (b + d * y) * x = a + b * x + (c + d * x) * y := by ring
    rw [heq]
    exact h x hx y hy)
  refine (sq_le_sq₀ (mul_nonneg (mul_nonneg hr.le hs.le) (norm_nonneg d)) (norm_nonneg a)).1 ?_
  rw [mul_pow, mul_pow]
  nlinarith only [hx, hy]

/-- Contracting the two legs keeps the value nonzero when the radii have product greater
than one. The contraction retains the degree-zero and joint linear coefficients. -/
theorem bivariate_contract_ne_zero (a b c d : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s)
    (h : ∀ x : ℂ, ‖x‖ < r → ∀ y : ℂ, ‖y‖ < s →
      a + b * x + (c + d * x) * y ≠ 0) :
    a + d ≠ 0 := by
  have ha : a ≠ 0 := by simpa using h 0 (by simpa using hr) 0 (by simpa using hs)
  intro hsum
  have hd : d = -a := by
    calc
      d = (a + d) - a := by ring
      _ = -a := by rw [hsum, zero_sub]
  have hbound := bivariate_coefficient_bound a b c d hr hs h
  rw [hd, norm_neg] at hbound
  have hstrict := mul_lt_mul_of_pos_right hrs (norm_pos_iff.mpr ha)
  exact (not_lt_of_ge hbound) (by simpa only [one_mul] using hstrict)

end LeeYang6920
