import Sun524.StirlingDefs
import Sun524.ProfileDefs
import Sun524.Peak

/-!
# Pointwise limit of the rescaled WZ profile

Rounding to a summation index contributes at most one mesh width to the
centered coordinate. At this scale the quadratic term of the rate function
determines the limit.
-/

noncomputable section
open Filter Topology Real
namespace Sun524

private def peakIndex (y x : ℝ) := ⌊alpha*x + y*√x⌋₊

private theorem sqrt_unbounded : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx)

private theorem peak_nonneg (y : ℝ) : ∀ᶠ x : ℝ in atTop, 0 ≤ alpha*x + y*√x := by
  have h := tendsto_atTop_add_const_right atTop y (sqrt_unbounded.const_mul_atTop alpha_pos)
  filter_upwards [eventually_ge_atTop 0, h.eventually (eventually_ge_atTop 0)] with x hx hy
  have hprod := mul_nonneg hy (Real.sqrt_nonneg x)
  rw [add_mul, mul_assoc, Real.mul_self_sqrt hx] at hprod
  exact hprod

private theorem centered_index (y : ℝ) :
    Tendsto (fun x => ((peakIndex y x:ℝ) - alpha*x) / √x) atTop (𝓝 y) := by
  have hl := (tendsto_inv_atTop_zero.comp sqrt_unbounded).const_sub y
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hs := Real.sqrt_pos.mpr hx
    rw [Function.comp_apply, le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne']
    unfold peakIndex
    linarith [Nat.lt_floor_add_one (alpha*x + y*√x)]
  · filter_upwards [eventually_gt_atTop 0, peak_nonneg y] with x hx hy
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hx)]
    exact sub_le_iff_le_add'.mpr (Nat.floor_le hy)

private theorem relative_index (y : ℝ) :
    Tendsto (fun x => (peakIndex y x:ℝ)/x) atTop (𝓝 alpha) := by
  have h := ((centered_index y).mul (tendsto_inv_atTop_zero.comp sqrt_unbounded)).add_const alpha
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt hx.le]
  field_simp
  ring

private theorem rate_limit (y : ℝ) :
    Tendsto (fun x => x * rate ((peakIndex y x:ℝ)/x)) atTop (𝓝 (-12*y^2)) := by
  obtain ⟨h, hc, ha, heq⟩ := peak_taylor
  have hl := (hc.tendsto.comp (relative_index y)).mul ((centered_index y).pow 2)
  rw [ha] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0, (relative_index y).eventually heq] with x hx hrate
  rw [Function.comp_apply, hrate, div_pow, Real.sq_sqrt hx.le]
  field_simp

/-- The limiting Gaussian profile at a fixed centered coordinate. -/
theorem peak_limit (hl : LocalStirling) (y : ℝ) :
    Tendsto (fun x => profile alpha x y) atTop
      (𝓝 (√3 / (4*π^2*√π) * Real.exp (-12*y^2))) := by
  obtain ⟨δ, K, amplitude, hδ, _, hlocal, hamp⟩ := hl
  have hnear := ((relative_index y).sub_const alpha).abs
  rw [sub_self, abs_zero] at hnear
  apply ((hamp (peakIndex y) (relative_index y)).mul (rate_limit y).rexp).congr'
  filter_upwards [hlocal, hnear.eventually_lt_const hδ, peak_nonneg y] with x hf hd hn
  rw [mul_comm, ← (hf (peakIndex y x) hd).1, profile, if_pos hn]
  rfl

end Sun524
