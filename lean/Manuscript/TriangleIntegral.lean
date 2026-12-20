import Manuscript.RadialU
import Manuscript.Tail
import Manuscript.EnergyDeriv

/-! # The integral identity in Section 4

On each finite interval use continuity at the lower endpoint and
differentiate in the interior. Taking the upper endpoint to infinity
then recovers the integral representation of the shifted series.
-/

noncomputable section
open Filter Topology Set intervalIntegral
open MeasureTheory (volume)
namespace Sun518.MS

private theorem energy_integral (t : ℝ) (ht : 0 < t) {H : ℝ} (hH : 64 ≤ H) :
    t^3 * (∫ h in (64:ℝ)..H, Real.exp (t*L (p h)) * lp h * M h * F t (r h)) -
      1/375 * (∫ h in (64:ℝ)..H, Up h * radial t h) = energy t H - energy t 64 := by
  have hI := intervalIntegrable_F_r t 64 H ht le_rfl hH
  have hR : IntervalIntegrable (fun h => Up h * radial t h) volume 64 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hH]
    exact fun h hh => ((up_cont h hh.1).mul (radial_cont t ht h hh.1)).continuousWithinAt
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hI.const_mul (t^3)) (hR.const_mul (1/375))]
  refine integral_eq_sub_of_hasDerivAt_of_le hH
    (fun h hh => (energy_cont t ht h hh.1).mono Icc_subset_Ici_self)
    (fun h hh => (energy_deriv t ht h hh.1).congr_deriv ?_)
    ((hI.const_mul _).sub (hR.const_mul _))
  ring

/-- Integrate the differential identity for the infinite triangle from
its symmetric endpoint to infinity, using the radial beta integral. -/
theorem triangle_integral (t : ℝ) (ht : 0 < t) :
    Tendsto (fun H => edge t t/2 + t^3 * ∫ h in (64:ℝ)..H,
      Real.exp (t*L (p h)) * lp h * M h * F t (r h)) atTop (𝓝 (S t / (375 * J t^2))) := by
  have h₀ := tendsto_nhds_unique (energy_limit t ht 64 le_rfl) (tri_start t ht)
  have h := (energy_top t ht).add ((radial_from_U t ht).const_mul (1/375))
  rw [zero_add, div_mul_div_comm, one_mul] at h
  refine h.congr' ((eventually_ge_atTop 64).mono fun H hH => ?_)
  linear_combination h₀ - energy_integral t ht hH

/-- The proposition as an equality of absolutely convergent integrals. -/
theorem triangle_identity (t : ℝ) (ht : 0 < t) :
    S t / (375 * J t^2) = edge t t/2 + t^3 * ∫ h in Ioi (64:ℝ),
      Real.exp (t*L (p h)) * lp h * M h * F t (r h) :=
  tendsto_nhds_unique (triangle_integral t ht)
    (((tail_limit t ht).const_mul (t^3)).const_add (edge t t/2))

end Sun518.MS
