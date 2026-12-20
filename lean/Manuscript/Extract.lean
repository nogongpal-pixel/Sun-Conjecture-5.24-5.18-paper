import Manuscript.LogJ
import Sun518.Combine

/-! # Extraction of the coefficients in Section 7

Use the convergent expansion of the logarithm to replace the gamma
quotient by its cubic truncation in the reduction. The linear term in
the error has a coefficient of order two, leaving a sixth-order remainder.
-/

noncomputable section
open Real Filter Asymptotics Topology
namespace Sun518.MS

private theorem continuous_times_error {f g : ℝ → ℝ} {n : ℕ}
    (hf : ContinuousAt f 0) (hg : g =O[𝓝[>] (0:ℝ)] (fun t => t^n)) :
    (fun t => f t * g t) =O[𝓝[>] (0:ℝ)] (fun t => t^n) := by
  simpa only [one_mul] using
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).mul hg

private theorem quadratic_bound {f : ℝ → ℝ}
    (hf : (fun t => f t - (2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝[>] (0:ℝ)] (fun t => t^4)) :
    f =O[𝓝[>] (0:ℝ)] (fun t => t^2) := by
  have h₂ := isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)
  have h₄ := (continuous_times_error (f := fun t => t^2) (by fun_prop) h₂).congr_left
    (f₂ := fun t => t^4) (fun t => by ring)
  have hp := continuous_times_error (f := fun t => 2*π^2 - 62*zeta3*t) (by fun_prop) h₂
  exact ((hf.trans h₄).add hp).congr_left fun t => by ring

/-- The expansion of the Gamma quotient needed in the last algebraic step. -/
theorem J_cubic :
    (fun t => J t - (1 + 2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝[>] (0:ℝ)] (fun t => t^4) := by
  have hseries := logJ_cubic.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlog := quadratic_bound (f := fun t => log (J t)) hseries
  have hl : Tendsto (fun t => log (J t)) (𝓝[>] 0) (𝓝 0) :=
    hlog.trans_tendsto (by
      simpa using ((continuous_id'.pow 2 : Continuous (fun t : ℝ => t^2)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hexp : (fun t => J t - 1 - log (J t)) =O[𝓝[>] (0:ℝ)]
      (fun t => log (J t)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin, hl.abs.eventually
      (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with t ht ht'
    change 0 < t at ht
    have hj : 0 < J t := div_pos (Gamma_pos_of_pos (by positivity))
      (mul_pos (Gamma_pos_of_pos (by positivity)) (pow_pos (Gamma_pos_of_pos (by positivity)) _))
    rw [one_mul, norm_eq_abs, norm_of_nonneg (sq_nonneg _)]
    simpa only [exp_log hj] using abs_exp_sub_one_sub_id_le (x := log (J t)) ht'
  have hs := (hlog.pow 2).congr_right (g₂ := fun t => t^4) (fun t => by ring)
  exact ((hexp.trans hs).add hseries).congr_left fun t => by ring

/-- The error in the cubic approximation of `J` is multiplied by a factor
of order two. Thus fourth- and fifth-order terms of `J` are unnecessary. -/
theorem extract (h : Reduction) : Expansion := by
  unfold Reduction at h
  let δ (t : ℝ) := J t - 1
  let c (t : ℝ) := 2*π^2 - 62*zeta3*t
  have hd : δ =O[𝓝[>] (0:ℝ)] (fun t => t^2) :=
    quadratic_bound (J_cubic.congr_left fun t => by dsimp [δ]; ring)
  have h₂ := isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)
  have h₆ := isBigO_refl (fun t : ℝ => t^6) (𝓝[>] 0)
  have hlin := continuous_times_error
    (f := fun t => 10/3 - 8*π^2*t^2 - c t/(4*π^2)) (by unfold c; fun_prop) h₂
  have herror := ((hlin.sub (hd.const_mul_left (1/(4*π^2)))).mul J_cubic).congr_right
    (g₂ := fun t => t^6) (fun t => by ring)
  have hsq := continuous_times_error
    (f := fun t => 11/3 - 4*π^2*t^2) (by fun_prop)
    ((h₂.mul (hd.pow 2)).congr_right (g₂ := fun t => t^6) (fun t => by ring))
  have hpoly := continuous_times_error
    (f := fun t => -8*π^2*c t - 62^2*zeta3^2/(4*π^2)) (by unfold c; fun_prop) h₆
  unfold Expansion
  refine ((((h.add herror).add hsq).add hpoly).const_mul_left 375).congr_left fun t => ?_
  dsimp [mainPoly, δ, c]
  field_simp [pi_ne_zero]
  ring

end Sun518.MS
