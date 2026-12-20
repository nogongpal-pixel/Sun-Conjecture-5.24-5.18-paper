import Manuscript.GIDefs
import Manuscript.Small
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Identifying the constant term of the logarithmic solution

This calculation supplies the data used in the zero-balanced continuation.
The Wronskian first gives an unspecified constant. The finite part of the
Gauss moment at the origin will identify it without any pullback formula.
-/
noncomputable section
open Filter Topology Asymptotics Set Real
open MeasureTheory (volume)
namespace Sun518.MS

def remainderH (x : ℝ) := GH x + log x/(2*π)

theorem remainderH_cont : ContinuousOn remainderH (Ioc 0 1) :=
  fun x hx => (((H_analytic (1-x)
    (abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)).continuousAt.comp
      (continuousAt_const.sub (continuousAt_id' _))).add
        ((continuousAt_log hx.1.ne').div_const _)).continuousWithinAt

private theorem gauss_inv : ∀ᶠ x in 𝓝[>] (0:ℝ), v (4*x*(1-x)) = x := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with x hx
  rw [v, show 1-4*x*(1-x) = (1-2*x)^2 by ring, sqrt_sq (by linarith [hx.2])]
  ring

private theorem gauss_scale :
    Tendsto (fun x => 4*x*(1-x)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (to_zero.const_mul 4).mul (to_zero.const_sub 1),
      near0.mono fun _ hx => mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)⟩

theorem remainderH_limit {c : ℝ} (hc : Tendsto reg (𝓝[>] 0) (𝓝 c)) :
    Tendsto remainderH (𝓝[>] (0:ℝ)) (𝓝 (c + log 432 / (2*π))) := by
  have hs := G_at_zero.differentiableAt.hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simp only [zero_add, G_zero, smul_eq_mul] at hs
  have h := hc.add ((qZ_limit.mul hs).div G_limit one_ne_zero)
  rw [zero_mul,zero_div,add_zero] at h
  have hz : Tendsto (fun q => Z q + L q/(2*π)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    refine h.congr' (near0.mono fun q hq => ?_)
    have hG := G_pos q hq.1 hq.2.le
    simp only [reg,Pi.div_apply]
    field_simp [hq.1.ne']
    ring
  have hl := (to_zero.const_sub 1).log (by norm_num : (1:ℝ)-0 ≠ 0)
  have ht := (hz.comp gauss_scale).add ((hl.const_sub (log 432)).div_const (2*π))
  rw [sub_zero,log_one,sub_zero] at ht
  refine ht.congr' ((near0.and gauss_inv).mono fun x hx => ?_)
  have hp := hx.1.1
  have hl' := sub_pos.mpr hx.1.2
  simp only [Function.comp_apply, Z, hx.2, remainderH, GH,L]
  rw [show 4*x*(1-x)/1728 = x*(1-x)/432 by ring, log_div (by positivity) (by norm_num),log_mul hp.ne' hl'.ne']
  ring

theorem GH_vanish (t : ℝ) (ht : 0 < t) :
    Tendsto (fun x => x^t * GH x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,hc⟩ := reg_const
  have hreg : Tendsto reg (𝓝[>] 0) (𝓝 c) := by simpa using (hc.trans_tendsto to_zero).add_const c
  have h := ((to_zero.rpow_const (Or.inr ht.le)).mul (remainderH_limit hreg)).sub
    ((tendsto_log_mul_rpow_nhdsGT_zero ht).div_const (2*π))
  rw [zero_rpow ht.ne', zero_mul,zero_div,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun x => by unfold remainderH; ring)

theorem GH_split (t x : ℝ) : x^(t-1)*GH x =
    x^(t-1)*remainderH x - x^(t-1)*log x/(2*π) := by
  unfold remainderH
  ring

theorem GI_finite_part (t : ℝ) (ht : 0 < t)
    (hr : IntervalIntegrable (fun x => x^(t-1)*remainderH x) volume 0 1)
    (hl : IntervalIntegrable (fun x : ℝ => x^(t-1)*log x) volume 0 1)
    (he : (∫ x in (0:ℝ)..1, x^(t-1)*log x) = -1/t^2) :
    t * (∫ x in (0:ℝ)..1, x^(t-1)*remainderH x) = (t^2*GI t - 1/(2*π))/t := by
  unfold GI
  simp_rw [GH_split]
  rw [intervalIntegral.integral_sub hr (hl.div_const _),intervalIntegral.integral_div,he]
  field_simp
  ring

end Sun518.MS
