import Sun524.FGamma
import Sun524.PeakDefs

/-! # Exact separation of the exponential rate from the amplitude -/

noncomputable section
open Real
namespace Sun524

private def phase (y : ℝ) : ℝ := y * log y - y

/-- Rescaling the argument of the logarithm. The zero case includes the
transition index where the descending argument changes sign. -/
private theorem phase_scale (x y : ℝ) (hx : 0 < x) :
    phase y = x * (y/x * log (y/x)) + y * log x - y := by
  unfold phase
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_div hy hx.ne']
  field_simp
  ring

private theorem rate_phase (x k : ℝ) (hx : 0 < x) :
    x * rate (k/x) = log 4 * x + 4 * phase (x+k) - 4 * phase k -
      phase (x-2*k) - phase (3*x+2*k) := by
  unfold rate
  rw [phase_scale x (x+k) hx, phase_scale x k hx, phase_scale x (x-2*k) hx,
    phase_scale x (3*x+2*k) hx, show (x+k)/x = 1+k/x by field_simp,
    show (x-2*k)/x = 1-2*(k/x) by field_simp,
    show (3*x+2*k)/x = 3+2*(k/x) by field_simp]
  ring

private theorem exp_rate (x k : ℝ) (hx : 0 < x) :
    exp (x * rate (k/x)) = (4:ℝ)^x * exp (phase (x+k))^4 / exp (phase k)^4 /
      exp (phase (x-2*k)) / exp (phase (3*x+2*k)) := by
  rw [rate_phase x k hx, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),
    exp_sub, exp_sub, exp_sub, exp_add]
  simp only [← Real.exp_nat_mul, Nat.cast_ofNat]

theorem F_amp (x : ℝ) (hx : 2 ≤ x) (k : ℕ) :
    Real.sqrt x * F x k = Real.exp (x * rate ((k:ℝ)/x)) * amp x k := by
  have hx' : 0 < x := by linarith
  have hxk : 0 < x+k-1/2 := by linarith [show 0 ≤ (k:ℝ) by positivity]
  rw [F_gamma x hx k, exp_rate x k hx']
  unfold amp kNorm weight invWeight phase
  rw [show 1+2*((k:ℝ)/x) = (x+2*k)/x by field_simp,
    show 1+k/x-1/(2*x) = (x+(k:ℝ)-1/2)/x by field_simp,
    show k/x+1/(2*x) = ((k:ℝ)+1/2)/x by field_simp]
  field_simp
  rw [Real.sq_sqrt hx'.le, mul_comm x (K x)]

end Sun524
