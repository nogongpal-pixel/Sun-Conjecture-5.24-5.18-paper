import Sun524.WZDefs

/-! # The upper boundary in Section 2

Separating the rational factor from the hypergeometric factor reduces the
boundary calculation to a continuous function at the reciprocal index zero.
-/

noncomputable section
open Filter Topology

namespace Sun524

/-- One step in the gamma quotient for the comparison series. -/
theorem A_shift (x : ℝ) (hx : 0 ≤ x) :
    A (x+1) = (x+1/2)^5 / (4*(x+1)^5) * A x := by
  unfold A
  rw [neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 4), Real.rpow_neg_one,
      show x+1+1/2 = x+1/2+1 by ring, show 1+(x+1) = x+1+1 by ring,
      show 1+x = x+1 by ring,
      Real.Gamma_add_one (show x+1/2 ≠ 0 by positivity),
      Real.Gamma_add_one (show x+1 ≠ 0 by positivity),
      mul_left_comm (Real.sqrt Real.pi) (x+1), ← div_mul_div_comm, mul_pow, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring1

/-- Translation by one reverses the cosine sign. -/
theorem C_shift (x : ℝ) (hx : 0 ≤ x) :
    C (x+1) = -((x+1/2)^5 / (4*(x+1)^5)) * C x := by
  unfold C
  rw [mul_add, mul_one, Real.cos_add_pi, A_shift x hx]
  ring1

/-- Rescale the numerator and denominator of `D x k / k^4` by `k⁻⁶`. -/
private def scaledD (x t : ℝ) : ℝ :=
  x*(2*x+1)^2*(4-t^2)^2 *
      ((2*x+1)*(92*x^3-6*x^2-14*x+3)*t^2 + 4*(1+3*x*t)*(20*x^2+8*x-3)) /
    (16*(x+1)*(2*x-1)^4*(4-(2*x+1)*t)*(4+(6*x+1)*t))

private theorem scaledD_inv (x k : ℝ) (hk : k ≠ 0) :
    scaledD x k⁻¹ = D x k / k^4 := by
  unfold scaledD D L
  rw [← mul_div_mul_right _ _ (pow_ne_zero 6 hk), div_div]
  congr 1 <;> field_simp
  ring1

/-- Leading coefficient of the rational part of the upper boundary. -/
theorem D_limit (x : ℝ) (hx : 0 < x) (ha : 2*x-1 ≠ 0) :
    Tendsto (fun k : ℕ => D x k / (k:ℝ)^4) atTop
      (𝓝 (x*(2*x+1)^2*(20*x^2+8*x-3) / (4*(x+1)*(2*x-1)^4))) := by
  have hcont : ContinuousAt (scaledD x) 0 := by
    unfold scaledD
    refine ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_
    simp only [mul_zero, sub_zero, add_zero]
    positivity
  have hzero : scaledD x 0 = x*(2*x+1)^2*(20*x^2+8*x-3) / (4*(x+1)*(2*x-1)^4) := by
    unfold scaledD
    simp only [div_eq_mul_inv, mul_inv]
    ring1
  have hinv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [← hzero]
  refine (hcont.tendsto.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact scaledD_inv x k (by positivity)

/-- The upper identity in (2.5), given the asymptotic of the weight. -/
theorem G_limit (x : ℝ) (hx : 0 < x) (ha : 2*x-1 ≠ 0)
    (hw : Tendsto (fun k : ℕ => (k:ℝ)^4 * B x * W x k) atTop (𝓝 ((2*x-1)^2/16 * C x))) :
    Tendsto (G x) atTop (𝓝 (C (x+1) * N (x+1) - C x * N x - C x * p x / 64)) := by
  have heq : (2*x-1)^2/16 * C x *
      (x*(2*x+1)^2*(20*x^2+8*x-3) / (4*(x+1)*(2*x-1)^4)) =
      C (x+1) * N (x+1) - C x * N x - C x * p x / 64 := by
    rw [C_shift x hx.le]
    unfold N p
    rw [show 2*(x+1)-1 = 2*x+1 by ring]
    field_simp
    ring1
  rw [← heq]
  refine (hw.mul (D_limit x hx ha)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold G
  field_simp

end Sun524
