import Manuscript.Small
import Manuscript.Psi
import Manuscript.AsymJet

/-! # The Gauss continuation in the original hypergeometric variable -/

noncomputable section
namespace Sun518.MS
open Set Real Filter Topology Asymptotics

private theorem L_eq_log_v (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    L q = log (v q) + log (1-v q) - log 432 := by
  have hv := v_range q hq hq'.le
  have h₁ := hv.1
  have h₂ := sub_pos.mpr hv.2
  rw [L, show q/1728 = v q*(1-v q)/432 by linarith [q_eq q hq'],
    log_div (by positivity) (by norm_num), log_mul h₁.ne' h₂.ne']

private def logWeight (q : ℝ) := 1+|log (v q)|

private theorem one_logWeight : (fun _ => (1:ℝ)) =O[𝓝[>] (0:ℝ)] logWeight :=
  IsBigO.of_bound' (Eventually.of_forall fun q => by
    simp [logWeight, norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|log (v q)| by positivity)])

private theorem L_weight :
    (fun q => 1+|L q|) =O[𝓝[>] (0:ℝ)] logWeight := by
  have h₁ : (fun q => log (v q)) =O[𝓝[>] (0:ℝ)] logWeight :=
    IsBigO.of_bound' (Eventually.of_forall fun q => by
      simp [logWeight, norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|log (v q)| by positivity)])
  have h₂ := ((((v_limit.const_sub 1).log (by norm_num)).sub_const (log 432)).isBigO_one ℝ).trans
    one_logWeight
  have hl : L =O[𝓝[>] (0:ℝ)] logWeight := by
    refine (h₁.add h₂).congr' (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
    rw [L_eq_log_v q hq.1 hq.2]
    ring
  exact one_logWeight.add (hl.norm_left.congr_left fun _ => norm_eq_abs _)

private theorem log_compl_small :
    (fun q => log (1-v q)) =O[𝓝[>] (0:ℝ)] v := by
  have hf : DifferentiableAt ℝ (fun x : ℝ => log (1-x)) 0 :=
    ((differentiableAt_const _).sub differentiableAt_fun_id).log (by norm_num)
  simpa only [Function.comp_def, sub_zero, log_one] using
    (hf.hasDerivAt.isBigO_sub.comp_tendsto v_limit)

/-- Zero-balanced continuation at the point `1-v(q)`, with the constant
written in terms of the logarithmic derivatives of the Gamma function. -/
theorem Z_DLMF :
    (fun q => Z q - (2*psi 1 - psi (1/6) - psi (5/6) - log (v q))/(2*π)) =O[𝓝[>] (0:ℝ)]
      (fun q => v q * (1+|log (v q)|)) := by
  have hv : (fun q => q) =O[𝓝[>] (0:ℝ)] v := by
    apply IsBigO.of_bound 4
    filter_upwards [near0] with q hq
    have hp := v_pos q hq.1 hq.2.le
    rw [norm_of_nonneg hq.1.le, norm_of_nonneg hp.le]
    nlinarith [q_eq q hq.2]
  have h₁ := Z_asym.trans (hv.mul L_weight)
  have h₂ := ((log_compl_small.mul one_logWeight).congr_left (fun _ => mul_one _)).const_mul_left
    (1 / (2*π))
  refine (h₁.sub h₂).congr' (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
  dsimp only
  rw [psi_sixths, L_eq_log_v q hq.1 hq.2]
  ring

/-- Equivalent continuation in the original hypergeometric variable. -/
theorem H_DLMF :
    (fun x => H (1-x) - (2*psi 1 - psi (1/6) - psi (5/6) - log x)/(2*π)) =O[𝓝[>] (0:ℝ)]
      (fun x => x * (1+|log x|)) := by
  have hl : Tendsto (fun x => 4*x*(1-x)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, near0.mono fun x hx => ?_⟩
    · simpa using (to_zero.const_mul 4).mul (to_zero.const_sub 1)
    · exact mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)
  have hv : ∀ᶠ x in 𝓝[>] (0:ℝ), v (4*x*(1-x)) = x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with x hx
    rw [v, show 1-4*x*(1-x) = (1-2*x)^2 by ring, sqrt_sq (by linarith [hx.2])]
    ring
  exact (Z_DLMF.comp_tendsto hl).congr' (hv.mono fun x hx => by simp [Z, hx])
    (hv.mono fun x hx => by simp [hx])

end Sun518.MS
