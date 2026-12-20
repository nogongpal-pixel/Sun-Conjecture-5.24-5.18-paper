import Sun518.FluxDefs

/-! # The elementary contribution at the infinite endpoint -/

open Set Filter Topology intervalIntegral
namespace Sun518

theorem base_cont (s t h : ℝ) (hh : 64 ≤ h) : ContinuousAt (base s t) h := by
  have hpos : 0 < h-63 := by linarith
  unfold base
  fun_prop (disch := positivity)

theorem base_integral (s t H : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hH : 64 ≤ H) :
    (∫ h in (64:ℝ)..H, base s t h) =
      (1 - Real.exp (-(2*s+t)*Real.log (H-63))) / (2*s+t) := by
  let f := fun h => (1 - Real.exp (-(2*s+t)*Real.log (h-63))) / (2*s+t)
  have d (h : ℝ) (hh : h ∈ uIcc 64 H) : HasDerivAt f (base s t h) h := by
    rw [uIcc_of_le hH] at hh
    have hpos : 0 < h-63 := by linarith [hh.1]
    have dl := ((hasDerivAt_id' h).sub_const 63).log hpos.ne'
    refine ((((dl.const_mul (-(2*s+t))).exp).const_sub 1).div_const (2*s+t)).congr_deriv ?_
    unfold base
    field_simp
  have hI : IntervalIntegrable (base s t) MeasureTheory.volume 64 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hH]
    exact fun h hh => (base_cont s t h hh.1).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt d hI, show f 64 = 0 by norm_num [f], sub_zero]

theorem base_limit (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) :
    Tendsto (fun H => ∫ h in (64:ℝ)..H, base s t h) atTop (𝓝 (1/(2*s+t))) := by
  have hd : Tendsto (fun h : ℝ => h - 63) atTop atTop :=
    tendsto_atTop_add_const_right _ (-63) tendsto_id
  have hl := (Real.tendsto_log_atTop.comp hd).const_mul_atTop_of_neg
    (show -(2*s+t) < 0 by linarith)
  have he := ((Real.tendsto_exp_atBot.comp hl).const_sub 1).div_const (2*s+t)
  rw [sub_zero] at he
  exact he.congr' ((eventually_ge_atTop 64).mono fun H hH => (base_integral s t H hs ht hH).symm)

end Sun518
