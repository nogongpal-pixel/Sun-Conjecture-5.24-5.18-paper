import Manuscript.Gauss
import Manuscript.PullGreen

/-!
# The upper endpoint of the Mellin integral

In the variable s = √(1-q), the difference of squares is an odd analytic
function. The two singular terms in the pairing combine into a continuous
expression in the first two derivatives with respect to s.
-/

noncomputable section
open Real Filter Topology Set
namespace Sun518.MS

private def F (s : ℝ) := H ((1+s)/2)^2
private def E (s : ℝ) := F s - F (-s)
private def E₁ (s : ℝ) := deriv F s + deriv F (-s)
private def E₂ (s : ℝ) := deriv (deriv F) s - deriv (deriv F) (-s)
private def σ (q : ℝ) := √(1-q)

private theorem F_analytic (s : ℝ) (hs : |s| < 1) : AnalyticAt ℝ F s :=
  ((H_analytic _ (by rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2])).comp
    (show AnalyticAt ℝ (fun y : ℝ => (1+y)/2) s by fun_prop (disch := norm_num))).fun_pow 2

private theorem E_deriv (s : ℝ) (hs : |s| < 1) : HasDerivAt E (E₁ s) s := by
  simpa only [E, E₁, Function.comp_def, Pi.neg_apply, mul_neg, mul_one, sub_neg_eq_add] using
    (F_analytic s hs).differentiableAt.hasDerivAt.sub
      ((F_analytic (-s) (by simpa)).differentiableAt.hasDerivAt.comp s (hasDerivAt_id' s).neg)

private theorem E₁_deriv (s : ℝ) (hs : |s| < 1) : HasDerivAt E₁ (E₂ s) s := by
  simpa only [E₁, E₂, Function.comp_def, Pi.neg_apply, mul_neg, mul_one, ← sub_eq_add_neg] using
    (F_analytic s hs).deriv.differentiableAt.hasDerivAt.add
      ((F_analytic (-s) (by simpa)).deriv.differentiableAt.hasDerivAt.comp s (hasDerivAt_id' s).neg)

private theorem delta_eq (q : ℝ) : delta q = E (σ q) := by
  simp only [delta, E, F, G, Z, v, σ, ← sub_eq_add_neg,
    show 1-(1-√(1-q))/2 = (1+√(1-q))/2 by ring]

private theorem σ_pos (q : ℝ) (hq : q < 1) : 0 < σ q := sqrt_pos.mpr (sub_pos.mpr hq)

private theorem σ_lt (q : ℝ) (hq : 0 < q) (hq' : q < 1) : |σ q| < 1 := by
  rw [abs_of_pos (σ_pos q hq'), σ, sqrt_lt (sub_nonneg.mpr hq'.le) zero_le_one]

  linarith

private theorem σ_deriv (q : ℝ) (hq : q < 1) : HasDerivAt σ (-1/(2*σ q)) q :=
  ((hasDerivAt_id' q).const_sub 1).sqrt (sub_pos.mpr hq).ne'

private theorem σ_limit : Tendsto σ (𝓝[<] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.mono self_mem_nhdsWithin
    (fun q hq => (σ_pos q hq).ne')⟩
  simpa [σ] using (show Continuous σ from
    (continuous_const.sub continuous_id').sqrt).continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto

theorem delta_ratio : ∃ c : ℝ, Tendsto (fun q => delta q / √(1-q)) (𝓝[<] 1) (𝓝 c) := by
  refine ⟨E₁ 0, ((E_deriv 0 (by norm_num)).tendsto_slope_zero.comp σ_limit).congr ?_⟩
  simp [delta_eq, E, smul_eq_mul, σ, div_eq_inv_mul]

private theorem theta_delta (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    theta delta q = q*(E₁ (σ q)*(-1/(2*σ q))) := by
  rw [theta, show delta = E ∘ σ from funext delta_eq,
    ((E_deriv _ (σ_lt q hq hq')).comp q (σ_deriv q hq')).deriv]

private theorem theta_weighted (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (1-q) * jet delta q 1 = -q*σ q/2 * E₁ (σ q) := by
  have hp := σ_pos q hq'
  rw [show jet delta q 1 = theta delta q by rfl, theta_delta q hq hq',
    show 1-q = σ q ^ 2 from (sq_sqrt (sub_nonneg.mpr hq'.le)).symm]
  field_simp

/-- Cancellation of the singular first and second Euler derivatives. -/
private theorem theta_cancel (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (1-q)*jet delta q 2 - q/2*jet delta q 1 =
      q^2/4*E₂ (σ q) - q*σ q/2*E₁ (σ q) := by
  have hp := σ_pos q hq'
  have dd := (hasDerivAt_id' q).fun_mul (((E₁_deriv _ (σ_lt q hq hq')).comp q
    (σ_deriv q hq')).fun_mul ((hasDerivAt_const q (-1:ℝ)).fun_div
      ((σ_deriv q hq').const_mul 2) (by positivity)))
  have de := dd.congr_of_eventuallyEq (f₁ := theta delta)
    (Eventually.mono (Ioo_mem_nhds hq hq') (fun x hx => theta_delta x hx.1 hx.2))
  rw [show jet delta q 2 = q * deriv (theta delta) q by rfl,
    show jet delta q 1 = theta delta q by rfl, theta_delta q hq hq', de.deriv,
    show 1-q = σ q ^ 2 from (sq_sqrt (sub_nonneg.mpr hq'.le)).symm, Function.comp_apply]
  field_simp
  ring

theorem mellin_jet (t q : ℝ) (hq : 0 < q) (i : ℕ) :
    jet (fun y => y^t) q i = t^i * q^t := by
  induction i generalizing q
  · simp [jet]
  rename_i n ih
  have hd := ((Real.hasDerivAt_rpow_const (p := t) (.inl hq.ne')).const_mul (t^n)).congr_of_eventuallyEq
    (f₁ := theta^[n] (fun y => y^t)) ((eventually_gt_nhds hq).mono ih)
  rw [jet, Function.iterate_succ_apply', theta, hd.deriv, rpow_sub_one hq.ne', pow_succ]
  field_simp

private def smoothPair (t q : ℝ) := q^t *
  (((1-q)*t^2-q/2*t-5*q/36)*E (σ q) - t*(-q*σ q/2 * E₁ (σ q)) +
    (q^2/4 * E₂ (σ q) - q*σ q/2 * E₁ (σ q)))

private theorem pair_eq (t q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    pair q (jet (fun x => x^t) q) (jet delta q) = smoothPair t q := by
  simp only [pair, mellin_jet t q hq, smoothPair, ← theta_weighted q hq hq',
    ← theta_cancel q hq hq', ← delta_eq, show jet delta q 0 = delta q by rfl]
  ring

private theorem E₂_cont : ContinuousAt E₂ 0 := by
  have hf := (F_analytic 0 (by norm_num)).deriv.deriv.continuousAt
  exact hf.sub ((show ContinuousAt (deriv (deriv F)) (-(0:ℝ)) by simpa).comp
    (x := (0:ℝ)) continuousAt_id.neg)

private theorem smoothPair_cont (t : ℝ) : ContinuousAt (smoothPair t) 1 := by
  have hσ : ContinuousAt σ 1 := (continuousAt_const.sub continuousAt_id).sqrt
  have h₀ : ContinuousAt E (σ 1) := by simpa [σ] using (E_deriv 0 (by norm_num)).continuousAt
  have h₁ : ContinuousAt E₁ (σ 1) := by simpa [σ] using (E₁_deriv 0 (by norm_num)).continuousAt
  have h₂ : ContinuousAt E₂ (σ 1) := by simpa [σ] using E₂_cont
  unfold smoothPair
  fun_prop (disch := norm_num)

theorem mellin_upper (t : ℝ) :
    Tendsto (fun q => pair q (jet (fun x => x^t) q) (jet delta q)) (𝓝[<] 1) (𝓝 0) := by
  have h := (smoothPair_cont t).continuousWithinAt (s := Iio 1) |>.tendsto
  rw [show smoothPair t 1 = 0 by simp [smoothPair, σ, E, E₂]] at h
  exact h.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
    fun q hq => (pair_eq t q hq.1 hq.2).symm)

end Sun518.MS
