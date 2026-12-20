import Sun524.Density
import Sun524.Coefficients
import Sun524.Orthogonal
import Sun524.Angular
import Sun524.Parseval
import Sun524.HMoment
import Sun524.FMoment

/-! # Regularized Parseval calculation on the angle interval -/
noncomputable section
open Real intervalIntegral Filter Topology
open MeasureTheory (volume)
namespace Sun524

private def kernel (n : ℕ) (t : ℝ) : ℝ := coeff n * leg n (cos t)
private def series (t : ℝ) : ℝ := ∑' n : ℕ, kernel n t

private theorem kernel_cont (n : ℕ) : Continuous (kernel n) :=
  continuous_const.mul ((leg_continuous n).comp continuous_cos)

private theorem kernel_le (n : ℕ) (t : ℝ) : ‖kernel n t‖ ≤ ‖coeff n‖ :=
  (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _)
    (leg_bound _ _ ⟨neg_one_le_cos t,cos_le_one t⟩))

private theorem series_cont : Continuous series :=
  continuous_tsum kernel_cont coeff_summable kernel_le

private theorem integrate_series {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun n => ∫ t in (0:ℝ)..π, kernel n t * f t)
      (∫ t in (0:ℝ)..π, series t * f t) :=
  have hs (t : ℝ) : HasSum (fun n => kernel n t) (series t) :=
    (Summable.of_norm_bounded coeff_summable (fun n => kernel_le n t)).hasSum
  hasSum_integral_of_dominated_convergence (fun n t => ‖coeff n‖ * ‖f t‖)
    (fun n => ((kernel_cont n).mul hf).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (kernel_le n t) (norm_nonneg _)))
    (Eventually.of_forall fun t _ => coeff_summable.mul_right _)
    (by
      simp only [tsum_mul_right]
      exact (continuous_const.mul hf.norm).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ => (hs t).mul_right (f t))



private theorem series_moment (m : ℕ) :
    (∫ t in (0:ℝ)..π, sin t * series t * leg m (cos t)) = fVal m - hVal m :=
  have hm := integrate_series (continuous_sin.mul ((leg_continuous m).comp continuous_cos))
  have he (n : ℕ) : (∫ t in (0:ℝ)..π, kernel n t * (sin t * leg m (cos t))) =
      if n = m then fVal m - hVal m else 0 :=
    calc
      _ = ∫ t in (0:ℝ)..π, coeff n * (sin t * leg n (cos t) * leg m (cos t)) :=
        integral_congr fun t _ => by simp only [kernel]; ring
      _ = _ := by
        rw [integral_const_mul, leg_orthogonal]
        split
        · subst m; unfold coeff; field_simp
        · exact mul_zero _
  (integral_congr (g := fun t => series t * (sin t * leg m (cos t)))
    (fun t _ => by dsimp; ring)).trans
    (hm.unique ((hasSum_ite_eq m (fVal m - hVal m)).congr_fun he))

private theorem fcont : Continuous fMom := continuous_id.sub continuous_const
private theorem hcont : Continuous hMom := by unfold hMom; fun_prop


private theorem moment_integrable (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t => f t * leg n (cos t)) volume 0 π :=
  (hf.mul ((leg_continuous n).comp continuous_cos)).intervalIntegrable _ _

private theorem series_eq (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) π) :
    sin x * series x = fMom x - hMom x :=
  have he (n : ℕ) :
      (∫ t in (0:ℝ)..π, (sin t * series t - (fMom t - hMom t)) * leg n (cos t)) = 0 := by
    simp only [sub_mul, integral_sub (moment_integrable n (continuous_sin.mul series_cont))
      ((moment_integrable n fcont).sub (moment_integrable n hcont)),
      integral_sub (moment_integrable n fcont) (moment_integrable n hcont),
      series_moment, f_moment, h_moment, fVal, hVal, sub_self]
  sub_eq_zero.mp (angular_zero ((continuous_sin.mul series_cont).sub (fcont.sub hcont))
    leg_continuous he x hx)


private theorem integrate_kernel (n : ℕ) :
    (∫ t in (0:ℝ)..π, kernel n t * (fMom t + hMom t)) = coeff n * (fVal n + hVal n) :=
  calc
    _ = ∫ t in (0:ℝ)..π, coeff n * (fMom t * leg n (cos t) + hMom t * leg n (cos t)) :=
      integral_congr fun t _ => by simp only [kernel]; ring
    _ = _ := by rw [integral_const_mul, integral_add (moment_integrable n fcont)
        (moment_integrable n hcont), f_moment, h_moment]; rfl

/-- The divergent squares have never been integrated separately. -/
theorem legendre_identity : LegendreIdentity :=
  have hi := integrate_series (fcont.add hcont)
  have hsum : HasSum (fun n => coeff n * (fVal n + hVal n))
      (∫ t in (0:ℝ)..π, series t * (fMom t + hMom t)) :=
    hi.congr_fun (fun n => (integrate_kernel n).symm)
  legendre_of_parseval (by rwa [angular_integral series series_cont series_eq] at hsum)

end Sun524
