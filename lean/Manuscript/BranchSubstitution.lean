import Manuscript.BranchAnalytic

/-! # Quadratic substitution in the Gauss equation

For either inverse branch of `q = 4 w (1-w)`, the derivative is
`1 / (4 (1-2w))`. Keeping this sign in the denominator lets the same
calculation cover both branches.
-/

noncomputable section
open Filter Topology Set Real
namespace Sun518.MS

variable (H_analytic : ∀ z : ℝ, |z| < 1 → AnalyticAt ℝ H z)
variable (H_ode : ∀ z : ℝ, |z| < 1 → z*(1-z)*deriv (deriv H) z +
  (1-2*z)*deriv H z - 5/36*H z = 0)
include H_analytic H_ode in
theorem second_comp (w : ℝ → ℝ)
    (hw : ∀ q : ℝ, 0 < q → q < 1 → w q ∈ Ioo (0:ℝ) 1)
    (hs : ∀ q : ℝ, 0 < q → q < 1 → (1-2*w q)^2 = 1-q)
    (hd : ∀ q : ℝ, 0 < q → q < 1 → HasDerivAt w (1/(4*(1-2*w q))) q)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) : Second (H ∘ w) q := by
  have ha (x : ℝ) (hx : 0 < x) (hx' : x < 1) : |w x| < 1 := by
    rw [abs_of_pos (hw x hx hx').1]
    exact (hw x hx hx').2
  have d₁ (x : ℝ) (hx : 0 < x) (hx' : x < 1) :=
    (H_analytic _ (ha x hx hx')).differentiableAt.hasDerivAt.comp x (hd x hx hx')
  have he : theta (H ∘ w) =ᶠ[𝓝 q]
      (fun x => x * (deriv H (w x) * (1/(4*(1-2*w x))))) := by
    filter_upwards [eventually_gt_nhds hq, eventually_lt_nhds hq'] with x hx hx'
    rw [theta, (d₁ x hx hx').deriv]
  have hsq := hs q hq hq'
  have h0 : 1-2*w q ≠ 0 := by intro h; rw [h] at hsq; nlinarith
  have dw := hd q hq hq'
  have dd := (H_analytic _ (ha q hq hq')).deriv.differentiableAt.hasDerivAt.comp q dw
  have df := (hasDerivAt_const q (1:ℝ)).div
    (((dw.const_mul 2).const_sub 1).const_mul 4) (by dsimp; exact mul_ne_zero (by norm_num) h0)
  have d₂ := ((hasDerivAt_id' q).fun_mul (dd.fun_mul df)).congr_of_eventuallyEq he
  refine ⟨(d₁ q hq hq').differentiableAt, d₂.differentiableAt, ?_⟩
  rw [theta, d₂.deriv, he.eq_of_nhds, ← hsq]
  simp only [Function.comp_apply, Pi.div_apply]
  have heq := H_ode _ (ha q hq hq')
  field_simp
  have hqv : q = 4*w q*(1-w q) := by nlinarith only [hsq]
  linarith only [congrArg (fun z => z * (1-2*w q)) heq,
    congrArg (fun z => z * (1-2*w q) * deriv (deriv H) (w q)) hqv]

theorem v_sym (q : ℝ) : 1-2*v q = √(1-q) := by unfold v; ring

theorem first_second_of_ode
    (ha : ∀ z : ℝ, |z| < 1 → AnalyticAt ℝ H z)
    (he : ∀ z : ℝ, |z| < 1 → z*(1-z)*deriv (deriv H) z +
      (1-2*z)*deriv H z - 5/36*H z = 0)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) : Second G q := by
  refine second_comp ha he v (fun z hz hz' => v_range z hz hz'.le) ?_ ?_ q hq hq'
  · intro z _ hz
    rw [v_sym, sq_sqrt (sub_nonneg.mpr hz.le)]
  · intro z _ hz
    rw [v_sym]
    exact v_deriv z hz

theorem second_second_of_ode
    (ha : ∀ z : ℝ, |z| < 1 → AnalyticAt ℝ H z)
    (he : ∀ z : ℝ, |z| < 1 → z*(1-z)*deriv (deriv H) z +
      (1-2*z)*deriv H z - 5/36*H z = 0)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) : Second Z q := by
  have e (z : ℝ) : 1-2*(1-v z) = -√(1-z) := by rw [← v_sym]; ring
  refine second_comp ha he (fun z => 1-v z) ?_ ?_ ?_ q hq hq'
  · intro z hz hz'
    have hw := v_range z hz hz'.le
    constructor <;> linarith [hw.1, hw.2]
  · intro z _ hz
    rw [e, neg_sq, sq_sqrt (sub_nonneg.mpr hz.le)]
  · intro z _ hz
    rw [e, mul_neg, div_neg]
    exact (v_deriv z hz).const_sub 1

end Sun518.MS
