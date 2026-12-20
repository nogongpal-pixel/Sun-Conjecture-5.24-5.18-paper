import Sun524.Initial
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A sine integral for the finite part

The differences between consecutive even cosine coefficients of the kernel
are odd sine moments of a quadratic. They telescope to the desired integral
by the Riemann–Lebesgue lemma.
-/

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology

namespace Sun524

private def kernel (x : ℝ) := x * (π - x) / sin x

private theorem kernel_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    kernel x ≤ π^2/2 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  rw [kernel, div_le_iff₀ hs]
  calc
    _ ≤ x * π := by gcongr; linarith
    _ = π^2 / 2 * (2 / π * x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hx.le hx') (by positivity)

/-- Jordan's sine inequality bounds the kernel at both endpoints. -/
theorem sine_integrable :
    IntervalIntegrable (fun x => x * (Real.pi - x) / Real.sin x) volume 0 Real.pi := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).2
  have hc : IntegrableOn (fun _ : ℝ => π^2/2) (Ioo 0 π) :=
    integrableOn_const (by rw [Real.volume_Ioo]; finiteness)
  apply Integrable.mono' hc (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) hs)]
  rcases le_total x (π/2) with h | h
  · exact kernel_le hx.1 h
  · simpa only [kernel, sub_sub_cancel, sin_pi_sub, mul_comm (π - x)] using
      kernel_le (sub_pos.mpr hx.2) (by linarith)

private def coef (n : ℕ) := ∫ x in (0 : ℝ)..π, kernel x * cos (2*n*x)

/-- Apply Riemann–Lebesgue to the zero extension, at frequencies `n/π`. -/
private theorem coef_limit : Tendsto coef atTop (𝓝 0) := by
  let f (x : ℝ) : ℂ := ((Ioc 0 π).indicator kernel x : ℝ)
  have hf : Integrable f := by
    apply Integrable.ofReal
    exact (integrable_indicator_iff measurableSet_Ioc).mpr sine_integrable.1
  have hw : Tendsto (fun n : ℕ => (n : ℝ) / π) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const pi_pos).mono_right atTop_le_cocompact
  have h := (Complex.continuous_re.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact f).comp hw)
  rw [Complex.zero_re] at h
  apply h.congr'
  filter_upwards with n
  have hi : Integrable (fun x => fourierChar (-(x * (n / π))) • f x) := by
    simp_rw [mul_comm _ (n / π)]
    exact (Real.fourierIntegral_convergent_iff ((n : ℝ) / π)).2 hf
  simp only [Function.comp_apply, coef]
  rw [← RCLike.re_to_complex, ← integral_re hi, intervalIntegral.integral_of_le pi_pos.le,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.re_to_complex, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, f,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, Set.indicator_mul_left]
  rw [show 2*π*-(x*(n/π)) = -(2*n*x) by field_simp, cos_neg, mul_comm]

/-- An antiderivative obtained by integrating the quadratic by parts twice. -/
private def primitive (w x : ℝ) : ℝ :=
  -(x * (π-x) * cos (w*x)) / w + (π-2*x)*sin (w*x) / w^2 - 2*cos (w*x) / w^3

private theorem primitive_deriv (w : ℝ) (hw : 0 < w) (x : ℝ) :
    HasDerivAt (primitive w) (x*(π-x)*sin (w*x)) x := by
  have hi := hasDerivAt_id' x
  have hs := (hi.const_mul w).sin
  have hc := (hi.const_mul w).cos
  have hd := (((((hi.mul (hi.const_sub π)).mul hc).neg.div_const w).add
    ((((hi.const_mul 2).const_sub π).mul hs).div_const (w^2))).sub
    ((hc.const_mul 2).div_const (w^3)))
  convert hd using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

private theorem odd_moment (n : ℕ) :
    (∫ x in (0 : ℝ)..π, x*(π-x)*sin ((2*n+1)*x)) = 4/(2*n+1)^3 := by
  have h : 0 < 2*(n : ℝ)+1 := by positivity
  have hc : cos ((2*n+1)*π) = -1 := by
    rw [show (2*n+1)*π = n*(2*π)+π by ring, cos_nat_mul_two_pi_add_pi]
  have hs : sin ((2*n+1)*π) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      sin_nat_mul_pi (2*n+1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv _ h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [primitive, hc, hs, mul_zero, sin_zero, cos_zero]
  ring

private theorem coef_difference (n : ℕ) :
    coef n - coef (n+1) = 8 * (1/(2*n+1)^3) := by
  have hi (m : ℕ) : IntervalIntegrable (fun x => kernel x * cos (2*m*x)) volume 0 π :=
    sine_integrable.mul_continuousOn (by fun_prop)
  calc
    _ = ∫ x in (0 : ℝ)..π, 2 * (x*(π-x)*sin ((2*n+1)*x)) := by
      rw [coef, coef, ← intervalIntegral.integral_sub (hi n) (hi (n+1))]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le pi_pos.le] at hx
      rcases hx.1.eq_or_lt with h | h
      · subst x; simp [kernel]
      rcases hx.2.eq_or_lt with h' | h'
      · subst x; simp [kernel]
      have hs := sin_pos_of_pos_of_lt_pi h h'
      have hcos : cos (2*n*x) - cos (2*((n+1:ℕ):ℝ)*x) = 2*sin ((2*n+1)*x)*sin x := by
        rw [Nat.cast_succ, show 2*n*x = (2*n+1)*x-x by ring,
          show 2*((n:ℝ)+1)*x = (2*n+1)*x+x by ring, cos_sub, cos_add]
        ring
      dsimp only
      rw [← mul_sub, hcos, kernel]
      field_simp
    _ = _ := by rw [intervalIntegral.integral_const_mul, odd_moment]; ring

/-- The integral in the finite part is seven times Apéry's constant. -/
theorem sine_integral :
    (∫ x in (0 : ℝ)..Real.pi, x*(Real.pi-x)/Real.sin x) = 7*zeta3 := by
  have h := (odd_cubes.mul_left 8).tendsto_sum_nat
  simp_rw [← coef_difference, Finset.sum_range_sub'] at h
  have he := tendsto_nhds_unique (coef_limit.const_sub (coef 0)) h
  rw [sub_zero] at he
  have h0 : coef 0 = ∫ x in (0 : ℝ)..π, x*(π-x)/sin x := by simp [coef, kernel]
  rw [← h0, he]
  ring

end Sun524
