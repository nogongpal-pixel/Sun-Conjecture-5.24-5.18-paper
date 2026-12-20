import Sun518.Defs

/-! # Uniform decay of the common exponential factor -/

namespace Sun518

theorem front_bound (z : ℂ) (t x : ℝ) (hz : ‖z‖ < 1/16) (ht : 0 ≤ t) (hx : 1 ≤ x) :
    ‖Complex.exp (-(2*z+t)*Real.log x) / (x:ℂ)‖ * (1/x) ≤ x^(-(3/2):ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hz₀ := (abs_le.mp (Complex.abs_re_le_norm z)).1
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hx₀.le,
    Complex.re_mul_ofReal, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
    show (2*z).re = 2 * z.re by simp [Complex.mul_re], mul_comm _ (Real.log x),
    ← Real.rpow_def_of_pos hx₀, ← Real.rpow_sub_one hx₀.ne', one_div, ← div_eq_mul_inv,
    ← Real.rpow_sub_one hx₀.ne']
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end Sun518
