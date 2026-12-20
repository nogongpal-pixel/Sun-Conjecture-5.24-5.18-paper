import Sun518.Defs

/-! # The change of variables in Section 3

The real parameter runs from 64 to infinity. We keep the derivatives at
the turning point of `p` in the statements, so no division by `lp` is needed.
-/

noncomputable section
open Filter Topology Set
namespace Sun518

theorem M_pos (h : ℝ) (hh : 64 ≤ h) : 0 < M h := by
  have : 0 < h := by linarith
  unfold M
  positivity

theorem M_sq (h : ℝ) (hh : 64 ≤ h) : M h ^ 2 = (h+256)/(h+16) := by
  have : 0 < h := by linarith
  exact Real.sq_sqrt (by positivity)

theorem M64 : M 64 = 2 := by
  have hs := M_sq 64 le_rfl
  have hp := M_pos 64 le_rfl
  norm_num at hs
  nlinarith

theorem M_deriv (h : ℝ) (hh : 64 ≤ h) : HasDerivAt M (mu h * M h) h := by
  have hp : 0 < h := by linarith
  have hm := M_pos h hh
  have d := hasDerivAt_id' h
  have dq := (d.add_const 256).div (d.add_const 16) (by dsimp; positivity)
  convert dq.sqrt (by simp only [Pi.div_apply]; positivity) using 1
  change mu h * M h = (1 * (h+16) - (h+256) * 1) / (h+16)^2 / (2 * M h)
  rw [eq_div_iff (by positivity), show mu h * M h * (2 * M h) = 2 * mu h * M h ^ 2 by ring,
    M_sq h hh]
  unfold mu
  field_simp
  ring

theorem r_pos (h : ℝ) (hh : 64 ≤ h) : 0 < r h := by
  have : 0 < h := by linarith
  unfold r
  positivity

theorem p_pos (h : ℝ) (hh : 64 ≤ h) : 0 < p h := by
  have : 0 < h := by linarith
  unfold p
  positivity

theorem U_nonneg (h : ℝ) (hh : 64 ≤ h) : 0 ≤ U h :=
  div_nonneg (sub_nonneg.mpr hh) (Real.sqrt_nonneg _)

theorem U_lt_one (h : ℝ) (hh : 64 ≤ h) : U h < 1 := by
  have hp : 0 < h := by linarith
  unfold U
  rw [div_lt_one (by positivity), Real.lt_sqrt (by linarith)]
  nlinarith

theorem Up_pos (h : ℝ) (hh : 64 ≤ h) : 0 < Up h := by
  have : 0 < h := by linarith
  have := M_pos h hh
  unfold Up
  positivity

theorem rp_eq (h : ℝ) (hh : 64 ≤ h) : r h * p h = rho * (1 - U h ^ 2) ^ 3 := by
  have : 0 < h := by linarith
  unfold r p rho U
  rw [div_pow (h - 64), Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem r_deriv (h : ℝ) (hh : 64 ≤ h) : HasDerivAt r (lr h * r h) h := by
  have : 0 < h := by linarith
  have d := hasDerivAt_id' h
  convert (d.const_mul 1728).div ((d.add_const 16).pow 3) (by simp only [Pi.pow_apply]; positivity)
    using 1
  simp only [Pi.pow_apply, lr, r]
  field_simp
  ring

theorem p_deriv (h : ℝ) (hh : 64 ≤ h) : HasDerivAt p (lp h * p h) h := by
  have : 0 < h := by linarith
  have d := hasDerivAt_id' h
  convert ((d.pow 2).const_mul 1728).div ((d.add_const 256).pow 3)
    (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [Pi.pow_apply, lp, p]
  field_simp
  ring

theorem U_eq (h : ℝ) (hh : 0 < h) : U h = (h-64) / ((h+16) * M h) := by
  unfold U M
  rw [show (h+16) * (h+256) = (h+16)^2 * ((h+256) / (h+16)) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem U_deriv (h : ℝ) (hh : 64 ≤ h) : HasDerivAt U (Up h) h := by
  have hp : 0 < h := by linarith
  have hm := M_pos h hh
  have d := hasDerivAt_id' h
  have dq := (d.sub_const 64).div ((d.add_const 16).mul (M_deriv h hh))
    (by simp only [Pi.mul_apply]; positivity)
  apply HasDerivAt.congr_of_eventuallyEq _ (show U =ᶠ[𝓝 h]
    (fun z => z - 64) / ((fun z => z + 16) * M) from
      (eventually_gt_nhds hp).mono (fun z hz => U_eq z hz))
  convert dq using 1
  simp only [Pi.mul_apply, mu, Up]
  field_simp
  ring

theorem r64 : r 64 = u := by norm_num [r, u]
theorem p64 : p 64 = u := by norm_num [p, u]
theorem U64 : U 64 = 0 := by norm_num [U]
theorem p512 : p 512 = 1 := by norm_num [p]
theorem r512 : r 512 = 8 / 1331 := by norm_num [r]

theorem M512 : M 512 = 4 / Real.sqrt 11 := by
  unfold M
  rw [show ((512:ℝ)+256)/(512+16) = 4^2 / 11 by norm_num, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem U512 : U 512 = 7 / (3 * Real.sqrt 11) := by
  rw [U_eq 512 (by norm_num), M512]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]

theorem strictMonoOn_U : StrictMonoOn U (Ici 64) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun h hh =>
    (U_deriv h hh).continuousAt.continuousWithinAt) ?_
  intro h hh
  have h₀ : 64 ≤ h := interior_subset hh
  rw [(U_deriv h h₀).deriv]
  exact Up_pos h h₀

theorem lr_neg (h : ℝ) (hh : 64 ≤ h) : lr h < 0 := by
  have : 0 < h := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by positivity)

theorem strictAntiOn_r : StrictAntiOn r (Ici 64) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun h hh =>
    (r_deriv h hh).continuousAt.continuousWithinAt) ?_
  intro h hh
  have h₀ : 64 ≤ h := interior_subset hh
  rw [(r_deriv h h₀).deriv]
  exact mul_neg_of_neg_of_pos (lr_neg h h₀) (r_pos h h₀)

theorem strictMonoOn_p : StrictMonoOn p (Icc 64 512) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun h hh =>
    (p_deriv h hh.1).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro h hh
  have hp : 0 < h := lt_trans (by norm_num) hh.1
  rw [(p_deriv h hh.1.le).deriv]
  exact mul_pos (div_pos (sub_pos.mpr hh.2) (by positivity)) (p_pos h hh.1.le)

theorem strictAntiOn_p : StrictAntiOn p (Ici 512) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun h hh =>
    (p_deriv h (le_trans (by norm_num : (64 : ℝ) ≤ 512) hh)).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro h hh
  have h₀ : 64 ≤ h := le_trans (by norm_num : (64 : ℝ) ≤ 512) (le_of_lt hh)
  have hp : 0 < h := by linarith
  rw [(p_deriv h h₀).deriv]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hh) (by positivity)) (p_pos h h₀)

theorem r_le_u (h : ℝ) (hh : 64 ≤ h) : r h ≤ u :=
  (strictAntiOn_r.antitoneOn (left_mem_Ici) hh hh).trans_eq r64

theorem p_le_one (h : ℝ) (hh : 64 ≤ h) : p h ≤ 1 := by
  rw [← p512]
  rcases le_total h 512 with h₁ | h₁
  · exact strictMonoOn_p.monotoneOn ⟨hh, h₁⟩ ⟨by norm_num, le_rfl⟩ h₁
  · exact strictAntiOn_p.antitoneOn left_mem_Ici h₁ h₁

theorem M_le_two (h : ℝ) (hh : 64 ≤ h) : M h ≤ 2 := by
  have hl : M h ^ 2 ≤ 2 ^ 2 := by
    rw [M_sq h hh, div_le_iff₀ (by linarith)]
    linarith
  nlinarith

theorem one_le_M (h : ℝ) (hh : 64 ≤ h) : 1 ≤ M h := by
  have hl : 1 ≤ M h ^ 2 := by
    rw [M_sq h hh, le_div_iff₀ (by linarith)]
    linarith
  nlinarith [M_pos h hh]

theorem p_lt_one (h : ℝ) (hh : 64 ≤ h) (hne : h ≠ 512) : p h < 1 := by
  rw [← p512]
  rcases lt_or_gt_of_ne hne with h₁ | h₁
  · exact strictMonoOn_p ⟨hh, h₁.le⟩ ⟨by norm_num, le_rfl⟩ h₁
  · exact strictAntiOn_p left_mem_Ici h₁.le h₁

/-! ## Limits at the infinite endpoint -/

private theorem tendsto_ratio (a b : ℝ) :
    Tendsto (fun h : ℝ => (h+a)/(h+b)) atTop (𝓝 1) := by
  have e (c : ℝ) : Tendsto (fun h : ℝ => 1 + c * h⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c |>.const_add 1
  have f := (e a).div (e b) one_ne_zero
  rw [div_one] at f
  refine f.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  simp only [Pi.div_apply]
  rw [show 1 + a * h⁻¹ = (h+a)/h by field_simp, show 1 + b * h⁻¹ = (h+b)/h by field_simp,
    div_div_div_cancel_right₀ (ne_of_gt hh)]

theorem tendsto_M : Tendsto M atTop (𝓝 1) := by
  simpa only [Real.sqrt_one] using (tendsto_ratio 256 16).sqrt

theorem tendsto_U : Tendsto U atTop (𝓝 1) := by
  have f := (tendsto_ratio (-64) 16).div tendsto_M one_ne_zero
  rw [div_one] at f
  refine f.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  rw [Pi.div_apply, U_eq h hh, sub_eq_add_neg, div_div]

theorem tendsto_r : Tendsto r atTop (𝓝 0) := by
  have f := ((tendsto_ratio 0 16).pow 3).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  have d := f.const_mul 1728
  norm_num at d
  refine d.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  unfold r
  field_simp

theorem tendsto_p : Tendsto p atTop (𝓝 0) := by
  have f := ((tendsto_ratio 0 256).pow 3).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have d := f.const_mul 1728
  norm_num at d
  refine d.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  unfold p
  field_simp

end Sun518
