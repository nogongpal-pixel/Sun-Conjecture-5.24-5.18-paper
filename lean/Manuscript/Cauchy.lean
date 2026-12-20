import Manuscript.Defs
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The Cauchy estimate used on the two branches of the integral -/

noncomputable section
open Filter Set Topology Asymptotics Metric Real
open scoped NNReal
namespace Sun518.MS

theorem coeff_norm (f : ℂ → ℂ) (R K : ℝ)
    (hR : 0 < R) (hR' : R < 1/8)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K) (n : ℕ) :
    ‖cauchyPowerSeries f 0 R n‖ ≤ K * R⁻¹^n := by
  have he (θ : ℝ) : ‖circleMap 0 R θ‖ < 1/8 := by rwa [norm_circleMap_zero,abs_of_pos hR]
  have hc : Continuous (fun θ => ‖f (circleMap 0 R θ)‖) :=
    continuous_iff_continuousAt.mpr fun θ =>
      ((hd _ (he θ)).continuousAt.comp (show ContinuousAt (circleMap 0 R) θ from by fun_prop)).norm
  have h := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*π)
    (hc.intervalIntegrable _ _ (μ := MeasureTheory.volume)) intervalIntegrable_const
      (fun θ _ => hb _ (he θ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  refine (norm_cauchyPowerSeries_le f 0 R n).trans ?_
  rw [abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (by positivity : 0 < 2*π)).mpr h) (by positivity)

def realCoeff (f : ℂ → ℂ) (R : ℝ) (n : ℕ) :=
  (cauchyPowerSeries f 0 R n (fun _ => 1)).re

private theorem coeff_re (f : ℂ → ℂ) (R t : ℝ) (n : ℕ) :
    (cauchyPowerSeries f 0 R n (fun _ => (t:ℂ))).re = t^n * realCoeff f R n := by
  simp [realCoeff, Complex.mul_re, ← Complex.ofReal_pow]

theorem taylor_bound (f : ℂ → ℂ) (R K : ℝ)
    (hR : 0 < R) (hR' : R < 1/8)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K) (t : ℝ) (ht : 0 < t) (ht' : t < R) :
    |(f t).re - (realCoeff f R 0 + t*realCoeff f R 1 + t^2*realCoeff f R 2)| ≤
      K * (t/R)^3 / (1-t/R) := by
  let ρ : ℝ≥0 := ⟨R,hR.le⟩
  have hf : DifferentiableOn ℂ f (closedBall 0 (ρ:ℝ)) :=
    fun z hz => (hd _ ((mem_closedBall_zero_iff.mp hz).trans_lt hR')).differentiableWithinAt
  have hm : (t:ℂ) ∈ EMetric.ball (0:ℂ) ρ := by
    simpa only [Metric.emetric_ball_nnreal,mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg ht.le] using ht'
  have hs := (hf.hasFPowerSeriesOnBall (by exact hR)).hasSum hm
  rw [zero_add] at hs
  have hw (n : ℕ) : ‖cauchyPowerSeries f 0 R n (fun _ => (t:ℂ))‖ ≤ K*(t/R)^n := by
    refine ((cauchyPowerSeries f 0 R n).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_right (coeff_norm f R K hR hR' hd hb n)
      (pow_nonneg ht.le n)).trans_eq (by rw [div_eq_mul_inv, mul_pow]; ring)
  have hh := norm_sub_le_of_geometric_bound_of_hasSum ((div_lt_one hR).mpr ht') hw hs 3
  rw [abs_sub_comm]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sub_re,
    Complex.add_re, coeff_re, pow_zero, one_mul, pow_one] using (Complex.abs_re_le_norm _).trans hh

theorem cauchy_coeffs (f : ℂ → ℂ) (g : ℝ → ℝ) (R K : ℝ)
    (hK : 0 < K) (hR : 0 < R) (hR' : R < 1/8)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K)
    (he : ∀ t : ℝ, 0 < t → t < 1/8 → (f t).re = g t) :
    ∃ a b c : ℝ, (fun t => g t - (a+t*b+t^2*c)) =O[𝓝[>] (0:ℝ)] (fun t => t^3) ∧
      ∀ t : ℝ, 0 < t → t < R → |g t - (a+t*b+t^2*c)| ≤ K * (t/R)^3 / (1-t/R) := by
  have h (t : ℝ) (ht : 0 < t) (ht' : t < R) :=
    taylor_bound f R K hR hR' hd hb t ht ht'
  have hh (t : ℝ) (ht : 0 < t) (ht' : t < R) :
      |g t - (realCoeff f R 0 + t*realCoeff f R 1 + t^2*realCoeff f R 2)| ≤ K*(t/R)^3/(1-t/R) :=
    (he t ht (ht'.trans hR')) ▸ h t ht ht'
  refine ⟨_, _, _, IsBigO.of_bound (2*K/R^3) ?_, hh⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < R/2 by positivity)] with t ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg ht.1.le 3)]
  have hhalf : t/R < 1/2 := (div_lt_iff₀ hR).mpr (by linarith [ht.2])
  refine (hh t ht.1 (by linarith [ht.2])).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-t/R)]
  have hp : 0 < 2*K/R^3*t^3 := by have := ht.1; positivity
  linarith [mul_lt_mul_of_pos_left hhalf hp, show K*(t/R)^3 = 2*K/R^3*t^3*(1/2) by ring]

end Sun518.MS
