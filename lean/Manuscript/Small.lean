import Manuscript.Wronskian
import Manuscript.GaussLimit
import Manuscript.BranchSecond

/-! # The coefficient of the logarithm at the singular endpoint -/
noncomputable section
open Filter Set Topology Asymptotics Real
namespace Sun518.MS

theorem near0 : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
theorem to_zero : Tendsto (fun q => q) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
theorem v_zero : v 0 = 0 := by norm_num [v]
theorem G_zero : G 0 = 1 := by rw [G, v_zero, H_zero]
theorem G_at_zero : AnalyticAt ℝ G 0 :=
  (H_analytic _ (by rw [v_zero]; norm_num)).comp (v_analytic_at 0 zero_lt_one)
theorem G_limit : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 1) :=
  G_zero ▸ G_at_zero.continuousAt.continuousWithinAt
theorem Gd_limit : Tendsto (deriv G) (𝓝[>] (0:ℝ)) (𝓝 (deriv G 0)) :=
  G_at_zero.deriv.continuousAt.continuousWithinAt
theorem v_limit : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) :=
  by simpa only [v_zero] using ((v_analytic_at 0 zero_lt_one).continuousAt.tendsto.comp to_zero)

theorem v_compl : Tendsto (fun q => 1 - v q) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using v_limit.const_sub 1,
    near0.mono fun q hq => sub_lt_self _ (v_pos q hq.1 hq.2.le)⟩

theorem q_eq (q : ℝ) (hq : q < 1) : q = 4 * v q * (1-v q) := by
  unfold v
  nlinarith [sq_sqrt (by linarith : 0 ≤ 1-q)]

theorem dZ (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    deriv Z q = deriv H (1-v q) * -(1/(4*√(1-q))) :=
  (((H_analytic _ (by
    have hv := v_range q hq hq'.le
    exact abs_lt.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩)).differentiableAt.hasDerivAt).comp q
    ((v_deriv q hq').const_sub 1)).deriv

theorem qZ_limit : Tendsto (fun q => q * Z q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (v_limit.const_sub 1).mul (H_limit_zero.comp v_compl)
  rw [mul_zero] at h
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [mul_zero] using h.const_mul 4).congr'
  filter_upwards [near0] with q hq
  simp only [Function.comp_apply, Z]
  linear_combination -H (1-v q) * q_eq q hq.2

theorem sqrt_limit : Tendsto (fun q => √(1-q)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  simpa using (to_zero.const_sub 1).sqrt

theorem thetaZ_limit : Tendsto (theta Z) (𝓝[>] (0:ℝ)) (𝓝 (-1/(2*π))) := by
  have h := (((v_limit.const_sub 1).mul (H_deriv_limit.comp v_compl)).div sqrt_limit one_ne_zero).neg
  simp only [sub_zero, one_mul, div_one, ← neg_div] at h
  apply h.congr'
  filter_upwards [near0] with q hq
  simp only [theta, dZ q hq.1 hq.2, Function.comp_apply, Pi.div_apply]
  rw [show q * (deriv H (1-v q) * -(1/(4*√(1-q)))) =
    4*v q*(1-v q) * (deriv H (1-v q) * -(1/(4*√(1-q)))) from congrArg (· * _) (q_eq q hq.2)]
  ring

theorem W_GZ {q : ℝ} (hq : 0 < q) (hq' : q < 1) : W G Z q = -1/(2*π) :=
  const_Ioo zero_lt_one (fun z hz => W_deriv hz.1 hz.2 (G_second _ hz.1 hz.2)
    (Z_second _ hz.1 hz.2))
    (by
      simpa only [mul_zero,zero_mul,one_mul, sub_zero] using
        (sqrt_limit.mul ((G_limit.mul thetaZ_limit).sub (qZ_limit.mul Gd_limit))).congr'
          (Eventually.of_forall (show ∀ x : ℝ, √(1-x)*(G x*theta Z x - x*Z x*deriv G x) =
          W G Z x from fun x => by simp only [W,theta,mul_left_comm,mul_assoc,mul_comm]))) ⟨hq,hq'⟩

theorem reg_const : ∃ c : ℝ, (fun q => reg q - c) =O[𝓝[>] (0:ℝ)] (fun q => q) :=
  reg_asym G_zero G_at_zero.differentiableAt (fun q hq hq' =>
    reg_deriv hq hq' (G_second q hq hq') (Z_second q hq hq')
      (G_pos q hq hq'.le) (W_GZ hq hq'))

theorem Z_log_limit : Tendsto (fun q => Z q / Real.log q) (𝓝[>] (0:ℝ)) (𝓝 (-1/(2*π))) := by
  obtain ⟨c,hc⟩ := reg_const
  have hl := (hc.trans_tendsto to_zero).add_const (c + log 1728/(2*π))
  have h := G_limit.mul ((hl.div_atBot tendsto_log_nhdsGT_zero).sub_const (1/(2*π)))
  rw [one_mul,zero_sub, ← neg_div] at h
  apply h.congr'
  filter_upwards [near0] with x hx
  have hg := G_pos x hx.1 hx.2.le
  have hh := log_neg hx.1 hx.2
  simp only [reg,L,log_div hx.1.ne' (by norm_num : (1728:ℝ) ≠ 0)]
  field_simp [hh.ne]
  ring

theorem G_cont (q : ℝ) (hq : q ∈ Ioc 0 1) : ContinuousAt G q :=
  (H_analytic _ (abs_lt.mpr ⟨by linarith [(v_range q hq.1 hq.2).1],
    (v_range q hq.1 hq.2).2⟩)).continuousAt.comp (show ContinuousAt v q from by unfold v; fun_prop)

theorem Z_cont (q : ℝ) (hq : q ∈ Ioc 0 1) : ContinuousAt Z q :=
  (H_analytic _ (abs_lt.mpr ⟨by linarith [(v_range q hq.1 hq.2).2],
    by linarith [(v_range q hq.1 hq.2).1]⟩)).continuousAt.comp
      (show ContinuousAt (fun x => 1-v x) q from by unfold v; fun_prop)

theorem phi_cont (j : ℕ) : ContinuousOn (phi j) (Ioc 0 1) :=
  fun q hq => ContinuousAt.continuousWithinAt (by
    have hg := G_cont q hq
    have hz := Z_cont q hq
    match j with
    | 0 => exact hg.pow 2
    | 1 => exact (continuousAt_const.mul hg).mul hz
    | _+2 => exact continuousAt_const.mul (hz.pow 2))

end Sun518.MS
