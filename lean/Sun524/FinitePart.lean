import Sun524.MDefs
import Sun524.Correction
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # The pole and finite part of the negative-index sum

Removing the simple pole from the Riemann zeta function gives an analytic
function at one. Its value cancels the contribution from the derivative of
the gamma factor in the leading term of the summand.
-/

noncomputable section
open Asymptotics Filter
open scoped Topology

namespace Sun524

local notation "γ" => Real.eulerMascheroniConstant

def shiftedZeta (t : ℝ) : ℝ := ∑' k : ℕ, 1 / ((k:ℝ)+1)^(1+4*t)

private theorem zeta_eq_shiftedZeta {t : ℝ} (ht : 0 < t) :
    riemannZeta ((↑(1+4*t : ℝ)) : ℂ) = (shiftedZeta t : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith), shiftedZeta,
    Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  norm_cast

/-- Restrict the removable singularity of `ζ(s) - 1/(s-1)` to the real axis. -/
theorem shiftedZeta_bound :
    (fun t => shiftedZeta t - 1/(4*t) - γ) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  let f (z : ℂ) := riemannZeta z - 1/(z-1)
  let F := Function.update f 1 (γ : ℂ)
  have ha : AnalyticAt ℂ F 1 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div)
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 1 at hz
    have hf : DifferentiableAt ℂ f z :=
      (differentiableAt_riemannZeta hz).sub
        ((differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz))
    exact hf.congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw _ _)
  have ha' : AnalyticAt ℂ F ↑(1 : ℝ) := by simpa using ha
  have hF : DifferentiableAt ℝ (fun x : ℝ => (F x).re) 1 :=
    ha'.differentiableAt.hasDerivAt.real_of_complex.differentiableAt
  have hg : DifferentiableAt ℝ (fun t : ℝ => (F ↑(1+4*t : ℝ)).re) 0 := by
    apply DifferentiableAt.comp (g := fun x : ℝ => (F x).re) (f := fun t : ℝ => 1+4*t)
    · simpa using hF
    · fun_prop
  refine (hg.isBigO_sub.mono nhdsWithin_le_nhds).congr' ?_ (Eventually.of_forall sub_zero)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hn : (↑(1+4*t : ℝ) : ℂ) ≠ 1 := by exact_mod_cast (by linarith : 1+4*t ≠ 1)
  simp only [F, mul_zero, add_zero, Complex.ofReal_one, Function.update_self,
    Function.update_of_ne hn, f, zeta_eq_shiftedZeta ht]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_sub]
  simp

theorem shiftedZeta_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => 1/((k:ℝ)+1)^(1+4*t)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+4*t)))

theorem regTerm_summable {t : ℝ} (ht : 0 < t) (hs : Summable (mTerm t)) :
    Summable (regTerm t) := by
  simpa only [regTerm, mul_one_div] using
    hs.sub ((shiftedZeta_summable ht).mul_left (2*Real.pi^2 / Real.Gamma (1-t)^4))

theorem mSum_split {t : ℝ} (ht : 0 < t) (hs : Summable (regTerm t)) :
    mSum t = 2*Real.pi^2 / Real.Gamma (1-t)^4 * shiftedZeta t + regSum t := by
  have hz := shiftedZeta_summable ht
  rw [shiftedZeta, regSum, ← tsum_mul_left, ← (hz.mul_left _).tsum_add hs]
  refine tsum_congr fun k => ?_
  unfold regTerm
  ring

private def prefactor (t : ℝ) : ℝ := A t / Real.Gamma (1-t)^4

private theorem prefactor_zero : prefactor 0 = 1 := by simp [prefactor, A_zero]

private theorem prefactor_smooth : ContDiffAt ℝ 2 prefactor 0 := by
  have h : ContDiffAt ℝ 2 (fun t => Real.Gamma (1-t)) 0 := by
    apply ContDiffAt.comp (g := Real.Gamma) (f := fun t => 1-t)
    · exact smooth_gamma (by norm_num)
    · fun_prop
  exact smooth_A.div (h.pow 4) (by simp)

private theorem prefactor_deriv : HasDerivAt prefactor (-12*Real.log 2 - 4*γ) 0 := by
  have h := Real.hasDerivAt_Gamma_one.comp_of_eq (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by simp)
  refine (A_deriv.fun_div (h.fun_pow 4) (by simp)).congr_deriv ?_
  norm_num [A_zero]

private theorem prefactor_bound :
    (fun t => (prefactor t - (1 + (-12*Real.log 2 - 4*γ)*t))/t)
      =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  have h := linear_expansion prefactor_smooth prefactor_zero prefactor_deriv
  refine (h.mul (isBigO_refl (fun t : ℝ => t⁻¹) _)).congr
    (fun t => (div_eq_mul_inv _ _).symm) fun t => ?_
  by_cases ht : t = 0
  · simp [ht]
  rw [sq, mul_inv_cancel_right₀ ht]

private theorem pole_bound :
    (fun t => 2*Real.pi^2 * prefactor t * shiftedZeta t -
      (Real.pi^2/(2*t) - 6*Real.pi^2*Real.log 2)) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  have hq : (fun t => prefactor t - 1) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
    simpa only [prefactor_zero, sub_zero] using
      (prefactor_deriv.differentiableAt.isBigO_sub.mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hb : prefactor =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (prefactor_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hz := (hb.mul shiftedZeta_bound).const_mul_left (2*Real.pi^2)
  simp only [one_mul] at hz
  have hd := prefactor_bound.const_mul_left (Real.pi^2/2)
  have hc := hq.const_mul_left (2*Real.pi^2*γ)
  refine ((hd.add hc).add hz).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  field_simp
  ring

/-- The finite part at the origin after multiplication by `A`. -/
theorem finite_part
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (regTerm t))
    (hd : DifferentiableAt ℝ regSum 0)
    (hv : regSum 0 = 6*Real.pi^2*Real.log 2 - 28*zeta3) :
    (fun t => A t * mSum t - (Real.pi^2/(2*t) - 28*zeta3)) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  have hr := (A_deriv.differentiableAt.fun_mul hd).isBigO_sub
  simp only [sub_zero, A_zero, one_mul, hv] at hr
  refine (pole_bound.add (hr.mono nhdsWithin_le_nhds)).congr' ?_ .rfl
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht'
  rw [mSum_split ht' ht]
  unfold prefactor
  ring

end Sun524
