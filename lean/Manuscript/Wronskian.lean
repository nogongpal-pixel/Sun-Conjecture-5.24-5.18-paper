import Manuscript.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Wronskian and the logarithmic solution at the regular singular point -/
noncomputable section
namespace Sun518.MS
open Filter Set Topology Asymptotics Real

def W (f g : ℝ → ℝ) (q : ℝ) :=
  Real.sqrt (1-q)*(f q * theta g q - g q * theta f q)

theorem W_deriv {f g : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hf : Second f q) (hg : Second g q) : HasDerivAt (W f g) 0 q := by
  have hd := (((hasDerivAt_id' q).const_sub 1).sqrt (by dsimp; linarith)).mul
    ((hf.1.hasDerivAt.mul hg.2.1.hasDerivAt).sub (hg.1.hasDerivAt.mul hf.2.1.hasDerivAt))
  convert hd using 1
  have hh : 0 < Real.sqrt (1-q) := Real.sqrt_pos.2 (by linarith)
  simp only [Pi.sub_apply, Pi.mul_apply, theta]
  field_simp
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1-q)]
  apply mul_left_cancel₀ hq.ne'
  have hf' := hf.2.2
  have hg' := hg.2.2
  simp only [theta] at hf' hg'
  linear_combination 2*g q * hf' - 2*f q * hg'

theorem const_Ioo {f : ℝ → ℝ} {b c : ℝ} (hb : 0 < b)
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f 0 x)
    (h : Tendsto f (𝓝[>] 0) (𝓝 c)) {x : ℝ} (hx : x ∈ Ioo 0 b) : f x = c :=
  tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.mono (Ioo_mem_nhdsGT hb)
      fun _ hy => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun _ hz => (hd _ hz).deriv) hx hy)) h

theorem primitive_limit (f : ℝ → ℝ) {a : ℝ}
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f x)
    (ha : Tendsto (deriv f) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    ∃ c : ℝ, (fun x => f x - c) =O[𝓝[>] (0:ℝ)] (fun x => x) := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd.and (ha.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))))
  have hm {x y : ℝ} (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) :
      ‖f x - f y‖ ≤ (‖a‖+1) * ‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun _ hz => (h hz).1) (fun _ hz => (h hz).2.le)
      (convex_Ioo _ _) hy hx
  have h0 : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hb' : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hx := ((h0.comp (tendsto_fst (g := 𝓝[>] (0:ℝ)))).sub (h0.comp tendsto_snd)).norm.const_mul (‖a‖+1)
  simp only [sub_zero, norm_zero, mul_zero, Function.comp_apply] at hx
  have hc : Cauchy (map f (𝓝[>] (0:ℝ))) :=
    cauchy_map_iff'.mpr (tendsto_uniformity_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (((tendsto_fst.eventually hb').and (tendsto_snd.eventually hb')).mono
          fun _ hx => (dist_eq_norm _ _).le.trans (hm hx.1 hx.2)) hx))
  obtain ⟨c,hc⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨c, IsBigO.of_bound (‖a‖+1) (hb'.mono fun x hx' => ?_)⟩
  simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := f x)).sub hc).norm
    (((tendsto_const_nhds (x := x)).sub h0).norm.const_mul (‖a‖+1))
    (hb'.mono fun _ hy => hm hx' hy)


def reg (q : ℝ) := Z q/G q + L q/(2*π)

theorem reg_deriv {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hg : Second G q) (hz : Second Z q) (hp : 0 < G q)
    (hw : W G Z q = -1/(2*π)) :
    HasDerivAt reg ((1 - 1/(Real.sqrt (1-q)*G q^2))/(2*π*q)) q := by
  have hL := (((hasDerivAt_id' q).div_const 1728).log
    (by dsimp; positivity)).div_const (2*π)
  convert ((hz.1.hasDerivAt.div hg.1.hasDerivAt hp.ne').add hL) using 1
  have hh := Real.sqrt_pos.mpr (by linarith : 0 < 1-q)
  unfold W theta at hw
  field_simp at hw ⊢
  linear_combination -hw

theorem reg_asym (hG0 : G 0 = 1) (hd : DifferentiableAt ℝ G 0)
    (hr : ∀ q : ℝ, 0 < q → q < 1 →
      HasDerivAt reg ((1 - 1/(Real.sqrt (1-q)*G q^2))/(2*π*q)) q) :
    ∃ c : ℝ, (fun q => reg q - c) =O[𝓝[>] (0:ℝ)] (fun q => q) := by
  let g : ℝ → ℝ := fun q => (1 - 1/(Real.sqrt (1-q)*G q^2))/(2*π)
  have h : DifferentiableAt ℝ g 0 :=
    ((differentiableAt_const _).sub ((differentiableAt_const _).div
      ((((differentiableAt_const _).sub differentiableAt_fun_id).sqrt (by simp)).mul
        (hd.pow 2)) (by simp [hG0]))).div_const _
  have hh : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  apply primitive_limit reg (a := deriv g 0) (hh.mono fun q hq => (hr q hq.1 hq.2).differentiableAt)
  apply (h.hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).congr'
  filter_upwards [hh] with q hq
  rw [(hr q hq.1 hq.2).deriv]
  simp [g, hG0]
  ring

end Sun518.MS
