import Sun524.Reduction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! # The correction from the initial row

All three rational prefactors in the correction contain `t^4`. After removing
this factor only their constant and linear terms affect the answer.
-/

open Asymptotics Filter
open scoped Topology

namespace Sun524

def BExpansion : Prop :=
  (fun t => B t - (1 - 8*Real.log 2*t)) =O[𝓝[>] (0 : ℝ)] (fun t => t^2)

def CExpansion : Prop :=
  (fun t => C t - (1 - 12*Real.log 2*t)) =O[𝓝[>] (0 : ℝ)] (fun t => t^2)

def JExpansion : Prop :=
  (fun t => J t - (1/4 + (1/4 - 4*Real.log 2 + 7/8*zeta3)*t))
    =O[𝓝[>] (0 : ℝ)] (fun t => t^2)

/-- A first-order expansion with quadratic remainder, valid on the right. -/
theorem linear_expansion {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 = a) (hd : HasDerivAt f b 0) :
    (fun t => f t - (a + b*t)) =O[𝓝[>] (0 : ℝ)] (fun t => t^2) := by
  obtain ⟨s, hs, hs'⟩ := hf.contDiffOn le_rfl (by norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  have hz : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (n := 2) (convex_ball (0 : ℝ) r) hz (hs'.mono hr')
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at ht
  simp only [sub_zero] at ht
  have h₂ := isBigO_const_mul_self (iteratedDeriv 2 f 0 / 2) (fun t : ℝ => t^2) (𝓝 0)
  refine ((ht.isBigO.add h₂).mono nhdsWithin_le_nhds).congr_left fun t => ?_
  rw [taylor_within_apply]
  have eq (k : ℕ) := iteratedDerivWithin_of_isOpen (n := k) (f := f) Metric.isOpen_ball hz
  norm_num [Finset.sum_range_succ, Nat.factorial, eq, h0, hd.deriv]
  ring

theorem smooth_gamma {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.Gamma x := by
  have h : AnalyticAt ℂ Complex.Gamma (x : ℂ) := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) _
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx)
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n h
    change 0 < z.re at hz
    rw [h, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr n.cast_nonneg)) hz
  exact (h.contDiffAt (n := 2)).real_of_complex

private theorem smooth_B : ContDiffAt ℝ 2 B 0 := by
  have h := smooth_gamma (x := 1) one_pos
  have h₁ (a : ℝ) : ContDiffAt ℝ 2 (fun t => Real.Gamma (a*t+1)) 0 := by
    apply ContDiffAt.comp (g := Real.Gamma) (f := fun t => a*t+1)
    · simpa using h
    · fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun t => Real.Gamma (t+1)) 0 := by
    simpa using h₁ 1
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => (256:ℝ)^t) 0 :=
    contDiffAt_const.rpow contDiffAt_id (by norm_num)
  exact ((h₁ 2 |>.pow 8).mul (h₁ 3)).div ((hp.mul (h₂.pow 13)).mul (h₁ 6)) (by simp)

theorem smooth_A : ContDiffAt ℝ 2 A 0 := by
  have h₁ : ContDiffAt ℝ 2 (fun t => Real.Gamma (t+1/2)) 0 := by
    apply ContDiffAt.comp (g := Real.Gamma) (f := fun t => t+1/2)
    · exact smooth_gamma (by norm_num)
    · fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun t => Real.Gamma (1+t)) 0 := by
    apply ContDiffAt.comp (g := Real.Gamma) (f := fun t => 1+t)
    · exact smooth_gamma (by norm_num)
    · fun_prop
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => (4:ℝ)^(-t)) 0 :=
    contDiffAt_const.rpow contDiffAt_id.neg (by norm_num)
  exact hp.mul ((h₁.div (contDiffAt_const.mul h₂) (by simp; positivity)).pow 5)

private theorem smooth_C : ContDiffAt ℝ 2 C 0 := by
  have hc : ContDiffAt ℝ 2 (fun t => Real.cos (Real.pi*t)) 0 := by fun_prop
  exact hc.mul smooth_A

theorem B_deriv : HasDerivAt B (-8*Real.log 2) 0 := by
  have h (a : ℝ) := Real.hasDerivAt_Gamma_one.comp_of_eq (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).const_mul a).add_const 1) (by simp)
  have h' := Real.hasDerivAt_Gamma_one.comp_of_eq (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).add_const 1) (by simp)
  have hp := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 256) 0).hasDerivAt
  have hl : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
  refine ((((h 2).fun_pow 8).fun_mul (h 3)).fun_div
    ((hp.fun_mul (h'.fun_pow 13)).fun_mul (h 6)) (by simp)).congr_deriv ?_
  norm_num [hl]
  ring

theorem A_zero : A 0 = 1 := by
  have hs : Real.sqrt Real.pi ≠ 0 := by positivity
  simp [-one_div, A, Real.Gamma_one_half_eq, hs]

theorem A_deriv : HasDerivAt A (-12*Real.log 2) 0 := by
  have h := Real.hasDerivAt_Gamma_one_half.comp_of_eq (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).add_const (1/2)) (by simp)
  have h' := Real.hasDerivAt_Gamma_one.comp_of_eq (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_add 1) (by simp)
  have hp := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 4) 0).hasDerivAt.comp_of_eq
    (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  have hs : Real.sqrt Real.pi ≠ 0 := by positivity
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hq := h.fun_div (h'.const_mul (Real.sqrt Real.pi)) (by simp [hs])
  refine (hp.fun_mul (hq.fun_pow 5)).congr_deriv ?_
  norm_num [hl, Real.Gamma_one_half_eq, hs]
  field_simp
  ring

theorem C_deriv : HasDerivAt C (-12*Real.log 2) 0 := by
  have hc := ((hasDerivAt_id' (0 : ℝ)).const_mul Real.pi).cos
  exact (hc.fun_mul A_deriv).congr_deriv (by simp)

theorem A_expansion :
    (fun t => A t - (1 - 12*Real.log 2*t)) =O[𝓝[>] (0 : ℝ)] (fun t => t^2) := by
  simpa only [neg_mul, sub_eq_add_neg] using linear_expansion smooth_A A_zero A_deriv

theorem B_expansion : BExpansion := by
  simpa only [BExpansion, neg_mul, sub_eq_add_neg] using
    linear_expansion smooth_B (a := 1) (by simp [B]) B_deriv

theorem C_expansion : CExpansion := by
  simpa only [CExpansion, neg_mul, sub_eq_add_neg] using
    linear_expansion smooth_C (a := 1) (by simp [C, A_zero]) C_deriv

private def FirstOrder (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (fun t => f t - (a + b*t)) =O[𝓝[>] (0 : ℝ)] (fun t => t^2)

private theorem bounded {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private theorem FirstOrder.mul {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : FirstOrder f a b) (hg : FirstOrder g c d) :
    FirstOrder (fun t => f t * g t) (a*c) (a*d + b*c) := by
  unfold FirstOrder at *
  have h₁ := bounded (f := fun t => a + b*t) (by fun_prop)
  have h₂ := bounded (f := fun t => c + d*t) (by fun_prop)
  have h₃ := bounded (f := fun t : ℝ => t^2) (by fun_prop)
  have hb : f =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    ((hf.trans h₃).add h₁).congr_left (fun t => sub_add_cancel _ _)
  have hfg := hb.mul hg
  have hgf := h₂.mul hf
  simp only [one_mul] at hfg hgf
  refine ((hfg.add hgf).add (isBigO_const_mul_self (b*d) _ _)).congr_left fun t => ?_
  ring

private theorem rational_linear {f r : ℝ → ℝ} {a b : ℝ} (hr : ContinuousAt r 0)
    (h : ∀ t, 2*t-1 ≠ 0 → r t * t^2 = f t - (a + b*t)) : FirstOrder f a b := by
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), 2*t-1 ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => 2*t-1) 0 by fun_prop).eventually_ne (by norm_num)
  have hb := (bounded hr).mul (isBigO_refl (fun t : ℝ => t^2) _)
  simp only [one_mul] at hb
  exact hb.congr' ((hne.filter_mono nhdsWithin_le_nhds).mono h) .rfl

private theorem N_linear :
    FirstOrder (fun t => -2/(2*t-1)^2) (-2) (-8) := by
  refine rational_linear (r := fun t => 8*(4*t-3)/(2*t-1)^2) (by fun_prop (disch := norm_num))
    fun t ht => ?_
  rw [div_mul_eq_mul_div, div_sub' (pow_ne_zero 2 ht), div_left_inj' (pow_ne_zero 2 ht)]
  ring

private theorem M_linear :
    FirstOrder (fun t => (6*t-1)*(3/2-t)/(2*t-1)^4) (-3/2) (-2) := by
  refine rational_linear (r := fun t => 2*(2*t+1)*(8*t^2-14*t+7)/(2*t-1)^4)
    (by fun_prop (disch := norm_num)) fun t ht => ?_
  rw [div_mul_eq_mul_div, div_sub' (pow_ne_zero 4 ht), div_left_inj' (pow_ne_zero 4 ht)]
  ring

private theorem H_linear :
    FirstOrder (fun t => 2*(t-1)*(2*t+1)^2/(2*t-1)^4) (-2) (-22) := by
  refine rational_linear (r := fun t => 8*(44*t^3-84*t^2+59*t-16)/(2*t-1)^4)
    (by fun_prop (disch := norm_num)) fun t ht => ?_
  rw [div_mul_eq_mul_div, div_sub' (pow_ne_zero 4 ht), div_left_inj' (pow_ne_zero 4 ht)]
  ring

theorem correction (hb : BExpansion) (hc : CExpansion) (hj : JExpansion) :
    (fun t => E t - 84*zeta3*t^5) =O[𝓝[>] (0 : ℝ)] (fun t => t^6) := by
  have hb' : FirstOrder B 1 (-8*Real.log 2) := by
    simpa only [FirstOrder, BExpansion, neg_mul, sub_eq_add_neg] using hb
  have hc' : FirstOrder C 1 (-12*Real.log 2) := by
    simpa only [FirstOrder, CExpansion, neg_mul, sub_eq_add_neg] using hc
  have hj' : FirstOrder J (1/4) (1/4 - 4*Real.log 2 + 7/8*zeta3) := hj
  have hcn := hc'.mul N_linear
  have hbm := hb'.mul M_linear
  have hbhj := (hb'.mul H_linear).mul hj'
  unfold FirstOrder at hcn hbm hbhj
  have h := ((hcn.sub hbm).sub hbhj).const_mul_left 48
  refine (h.mul (isBigO_refl (fun t : ℝ => t^4) _)).congr ?_
    (fun t => (pow_add t 2 4).symm)
  intro t
  unfold E N M H
  ring

end Sun524
