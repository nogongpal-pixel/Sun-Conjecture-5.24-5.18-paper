import Manuscript.LogPhi
import Manuscript.Mellin

/-! # The Mellin transform at zero and the difference between the branches -/

noncomputable section
open Real Filter Topology Asymptotics MeasureTheory Set
namespace Sun518.MS

theorem density_rpow (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (1728:ℝ)^t * density t q = q^(t-1) := by
  rw [density, L, log_div hq.ne' (by norm_num), rpow_sub_one hq.ne',
    rpow_def_of_pos hq, rpow_def_of_pos (by norm_num : (0:ℝ) < 1728),
    ← mul_div_assoc, ← exp_add, show log 1728*t + t*(log q - log 1728) = log q*t by ring]

private theorem delta_weight (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (1728:ℝ)^t * (1/(2*π^2) * (density t q * phi 2 q) - density t q * phi 0 q) =
      q^(t-1) * delta q := by
  rw [← density_rpow t hq]
  simp only [phi, delta]
  field_simp [pi_ne_zero]

theorem delta_integrable (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun q => q^(t-1)*delta q) volume 0 1 := by
  have h := phi_density_integrable zero_lt_one le_rfl ht
  refine IntervalIntegrable.congr ?_
    ((((h 2 (by decide)).const_mul (1/(2*π^2))).sub (h 0 (by decide))).const_mul (1728^t))
  exact fun q hq => delta_weight t (by rw [uIoc_of_le zero_le_one] at hq; exact hq.1)

private theorem delta_abg (t : ℝ) (ht : 0 < t) :
    t^3 * I delta t = (1728:ℝ)^t * (abg t 1 0/(2*π^2) - abg t 1 2) := by
  have h := phi_density_integrable zero_lt_one le_rfl ht
  have he : I delta t = ∫ q in (0:ℝ)..1, (1728:ℝ)^t *
      (1/(2*π^2) * (density t q * phi 2 q) - density t q * phi 0 q) := by
    symm
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun q hq =>
      delta_weight t (by rw [uIoc_of_le zero_le_one] at hq; exact hq.1))
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((h 2 (by decide)).const_mul (1/(2*π^2))) (h 0 (by decide)), intervalIntegral.integral_const_mul]
  norm_num [abg]
  ring

theorem delta_zero :
    Tendsto (fun t => t^3*I delta t) (𝓝[>] (0:ℝ)) (𝓝 (1/(2*π^2))) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpoly : Tendsto (fun t : ℝ => t^3) (𝓝[>] 0) (𝓝 0) := by simpa using h.pow 3
  have hA (j : ℕ) (hj : j ≤ 2) := ((abg_expansion zero_lt_one le_rfl j hj).trans_tendsto
    hpoly).add (h.pow j)
  have hp := ((continuous_const_rpow (by norm_num : (1728:ℝ) ≠ 0)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := hp.mul (((hA 0 (by decide)).div_const (2*π^2)).sub (hA 2 (by decide)))
  simp only [sub_add_cancel, zero_add, rpow_zero, one_mul, pow_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hl
  exact hl.congr' (Eventually.mono self_mem_nhdsWithin fun t ht =>
    (delta_abg t ht).symm)



theorem X_sub_Y (t q : ℝ) :
    X t q - Y t q = (1 - 8*π^2*t^2) * delta q := by
  simp only [X, Y, phi, delta]
  field_simp [pi_ne_zero]
  ring

theorem XY_integral {t : ℝ} (ht : 0 < t) :
    (∫ q in (0:ℝ)..1, density t q * X t q) +
      (∫ q in (1:ℝ)..0, density t q * Y t q) =
      (1 - 8*π^2*t^2) * 1728^(-t) * I delta t := by
  rw [intervalIntegral.integral_symm (0:ℝ) 1, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (X_integrable zero_lt_one le_rfl ht)
      (Y_integrable ht), I, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun q hq => ?_)
  rw [uIoc_of_le zero_le_one] at hq
  rw [← mul_sub, X_sub_Y, ← density_rpow t hq.1, rpow_neg (by norm_num : (0:ℝ) ≤ 1728)]
  field_simp

end Sun518.MS
