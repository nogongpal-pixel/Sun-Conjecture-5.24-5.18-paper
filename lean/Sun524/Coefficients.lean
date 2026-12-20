import Sun524.CoeffDefs
import Sun524.KLimit
import Mathlib.Analysis.PSeries

/-!
# Absolute summability of the regularized Legendre coefficients

Normalize the gamma quotient to have limit one. Its exact two-step
recurrence bounds its distance from one by a telescoping difference of
inverse squares, so no higher-order Stirling expansion is needed.
-/

noncomputable section
open Filter Topology Real
namespace Sun524

private def normalizedMoment (j : ℕ) : ℝ :=
  ((j:ℝ)+1/2)/2 * (Gamma (((j:ℝ)+1)/2) / Gamma (((j:ℝ)+2)/2))^2

private theorem moment_limit : Tendsto normalizedMoment atTop (𝓝 1) := by
  have hg := gamma_half_limit.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop (1/2:ℝ)).const_add 1).mul (hg.pow 2)
  rw [add_zero, one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hp : 0 < (j:ℝ) := by positivity
  rw [Function.comp_apply, div_pow, mul_pow, Real.sq_sqrt (by positivity), normalizedMoment,
    show ((j:ℝ)+1)/2 = j/2+1/2 by ring, show ((j:ℝ)+2)/2 = j/2+1 by ring]
  field_simp

private theorem moment_step (j : ℕ) :
    normalizedMoment (j+2) = normalizedMoment j +
      normalizedMoment j / ((2*(j:ℝ)+1)*(j+2)^2) := by
  unfold normalizedMoment
  rw [Nat.cast_add, Nat.cast_ofNat, show ((j:ℝ)+2+1)/2 = (j+1)/2+1 by ring,
    show ((j:ℝ)+2+2)/2 = (j+2)/2+1 by ring,
    Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
  field_simp
  ring

/-- A sequence increasing along each parity is bounded above by its limit. -/
private theorem le_limit_two_step {f : ℕ → ℝ} {b : ℝ} (hf : Tendsto f atTop (𝓝 b))
    (hs : ∀ n, f n ≤ f (n+2)) (j : ℕ) : f j ≤ b := by
  have ht : Tendsto (fun k : ℕ => j+2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ j+2*k by omega) tendsto_id
  apply ge_of_tendsto' (hf.comp ht)
  intro k
  change f j ≤ f (j+2*k)
  induction k with
  | zero => simp
  | succ k =>
    rw [show j+2*(k+1) = j+2*k+2 by omega]
    exact le_trans ‹_› (hs _)

private theorem moment_le_one (j : ℕ) : normalizedMoment j ≤ 1 := by
  refine le_limit_two_step moment_limit (fun n => ?_) j
  rw [moment_step]
  exact le_add_of_nonneg_right (by unfold normalizedMoment; positivity)

private theorem telescoping_bound (x : ℝ) (hx : 0 ≤ x) :
    1/((2*x+1)*(x+2)^2) ≤ 1/(x+1)^2 - 1/(x+3)^2 := by
  field_simp
  ring_nf
  linarith [sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4]

private theorem inverse_squares : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

private theorem moment_error (j : ℕ) : 1 - normalizedMoment j ≤ 1 / ((j:ℝ)+1)^2 := by
  have h := (moment_limit.add inverse_squares.tendsto_atTop_zero).neg
  have hs (n : ℕ) : -(normalizedMoment n + 1/((n:ℝ)+1)^2) ≤
      -(normalizedMoment (n+2) + 1/(((n+2:ℕ):ℝ)+1)^2) := by
    rw [moment_step, Nat.cast_add, Nat.cast_ofNat, show (n:ℝ)+2+1 = n+3 by ring]
    have hdiv := div_le_div_of_nonneg_right (moment_le_one n)
      (show 0 ≤ (2*(n:ℝ)+1)*(n+2)^2 by positivity)
    linarith [telescoping_bound n (by positivity)]
  have hle := le_limit_two_step h hs j
  linarith

theorem coeff_bound (n : ℕ) : ‖coeff n‖ ≤ π * (1 / ((n:ℝ)+1)^2) := by
  by_cases ho : Odd n
  · have he : coeff n = π * (1 - normalizedMoment n) := by
      rw [coeff, fVal, hVal, if_pos ho, if_pos ho, normalizedMoment]
      field_simp
      ring
    rw [he, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg pi_pos.le (sub_nonneg.mpr (moment_le_one n)))]
    exact mul_le_mul_of_nonneg_left (moment_error n) pi_pos.le
  · rw [coeff, fVal, hVal, if_neg ho, if_neg ho, sub_zero, mul_zero, norm_zero]
    positivity

theorem coeff_summable : Summable (fun n : ℕ => ‖coeff n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) coeff_bound (inverse_squares.mul_left π)

end Sun524
