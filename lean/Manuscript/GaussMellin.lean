import Manuscript.GIDefs
import Manuscript.GaussLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Mellin recurrence for the reflected Gauss solution

The Lagrange identity for the Gauss operator applied to `H (1-x)` and
`x^t` has a vanishing boundary term at both ends of the unit interval.
-/

noncomputable section
open Filter Topology Real MeasureTheory
namespace Sun518.MS

private def primitive (t x : ℝ) :=
  x^t * ((1-x) * (t*GH x + x*deriv H (1-x)))

private theorem primitive_deriv (t x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (primitive t)
      (t^2 * (x^(t-1)*GH x) - (t+1/6)*(t+5/6) * (x^(t+1-1)*GH x)) x := by
  have hv : |1-x| < 1 := abs_lt.mpr (by constructor <;> linarith)
  have ha := H_analytic (1-x) hv
  have d := hasDerivAt_id' x
  have dh := ha.differentiableAt.hasDerivAt.comp x (d.const_sub 1)
  have ddh := ha.deriv.differentiableAt.hasDerivAt.comp x (d.const_sub 1)
  refine ((Real.hasDerivAt_rpow_const (p := t) (Or.inl hx.ne')).fun_mul
    ((d.const_sub 1).fun_mul ((dh.const_mul t).fun_add (d.fun_mul ddh)))).congr_deriv ?_
  simp only [Function.comp_apply, GH, add_sub_cancel_right, show x^t = x^(t-1)*x by
    rw [rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']]
  linear_combination -(x^(t-1)*x) * H_ode (1-x) hv

private theorem primitive_left (t : ℝ) (ht : 0 < t)
    (hlim : Tendsto (fun x => x^t*GH x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (primitive t) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.const_sub 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx' using sub_lt_self 1 (Set.mem_Ioi.mp hx')
  have hd := (hx.rpow_const (Or.inr ht.le)).mul (H_deriv_limit.comp hv)
  unfold primitive
  simpa [Function.comp_def, zero_rpow ht.ne', mul_add, mul_assoc, mul_comm,
    mul_left_comm] using (hx.const_sub 1).mul ((hlim.const_mul t).add hd)

private theorem primitive_right (t : ℝ) : Tendsto (primitive t) (𝓝[<] 1) (𝓝 0) := by
  have ha := H_analytic (1-1) (by norm_num)
  have hc : ContinuousAt (primitive t) 1 := by
    unfold primitive GH
    have hs : ContinuousAt (fun x : ℝ => 1-x) 1 := by fun_prop
    exact (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
      (hs.mul ((continuousAt_const.mul (ha.continuousAt.comp hs)).add
        (continuousAt_id.mul (ha.deriv.continuousAt.comp hs))))
  simpa only [show primitive t 1 = 0 by simp [primitive]] using
    hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

theorem GI_rec (t : ℝ) (ht : 0 < t)
    (hi : ∀ u : ℝ, 0 < u → IntervalIntegrable (fun x => x^(u-1)*GH x) volume 0 1)
    (hlim : Tendsto (fun x => x^t*GH x) (𝓝[>] 0) (𝓝 0)) :
    t^2 * GI t = (t+1/6)*(t+5/6)*GI (t+1) := by
  have h₁ := (hi t ht).const_mul (t^2)
  have h₂ := (hi (t+1) (by positivity)).const_mul ((t+1/6)*(t+5/6))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => primitive_deriv t x hx.1 hx.2) (h₁.sub h₂)
    (primitive_left t ht hlim) (primitive_right t)
  simpa only [GI, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul, sub_zero, sub_eq_zero] using h

end Sun518.MS
