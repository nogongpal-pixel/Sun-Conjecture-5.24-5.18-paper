import Sun524.PeakDefs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.LHopital

/-! # The maximum of the exponential rate in Section 3

The two logarithmic singularities in the derivative occur at 0 and 1/2.
Continuity of the rate itself permits closed intervals with these endpoints.
-/

noncomputable section
namespace Sun524
open Real Filter Topology Set

theorem rate_continuous : Continuous rate := by
  unfold rate
  fun_prop

theorem rate_alpha : rate alpha = 0 := by
  have ha := alpha_pos
  have h₁ : log (1-2*alpha) = log 2 + 2*log alpha := by
    rw [alpha_left, log_mul (by norm_num) (by positivity), log_pow]
    norm_num
  have h₃ : log (3+2*alpha) = log 2 + 2*log (1+alpha) := by
    rw [alpha_right, log_mul (by norm_num) (by positivity), log_pow]
    norm_num
  have h₄ : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have h := congrArg log alpha_eq
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) ha.ne', log_one] at h
  unfold rate
  rw [h₁, h₃, h₄]
  linarith only [h]

private def rateSlope (a : ℝ) : ℝ :=
  4*log (1+a) - 4*log a + 2*log (1-2*a) - 2*log (3+2*a)

private theorem rate_deriv_expanded {a : ℝ} (ha : 0 < a) (hne : a ≠ 1/2) :
    HasDerivAt rate (rateSlope a) a := by
  have h := hasDerivAt_id' a
  have h₁ := (hasDerivAt_mul_log (show 1+a ≠ 0 by positivity)).comp a (h.const_add 1)
  have h₂ := (hasDerivAt_mul_log (show 1-2*a ≠ 0 by intro he; apply hne; linarith)).comp a
    ((h.const_mul 2).const_sub 1)
  have h₃ := (hasDerivAt_mul_log (show 3+2*a ≠ 0 by positivity)).comp a
    ((h.const_mul 2).const_add 3)
  have H := (((((h₁.const_mul 4).const_add (log 4)).fun_sub
    ((hasDerivAt_mul_log ha.ne').const_mul 4)).fun_sub h₂).fun_sub h₃)
  convert H using 1
  unfold rateSlope
  ring1

theorem rate_deriv {a : ℝ} (ha : 0 < a) (hne : a ≠ 1/2) :
    HasDerivAt rate (2*log (|1-2*a| *(1+a)^2 / (a^2*(3+2*a)))) a := by
  have h : |1-2*a| ≠ 0 := abs_ne_zero.mpr (by intro he; apply hne; linarith)
  rw [log_div (by positivity) (by positivity),
    log_mul h (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_abs]
  convert rate_deriv_expanded ha hne using 1
  unfold rateSlope
  push_cast
  ring1

theorem rate_deriv2 {a : ℝ} (ha : 0 < a) (hne : a ≠ 1/2) :
    HasDerivAt (deriv rate) (4*(1/(1+a) - 1/a - 1/(1-2*a) - 1/(3+2*a))) a := by
  refine HasDerivAt.congr_of_eventuallyEq (f := rateSlope) ?_ ?_
  · have h := hasDerivAt_id' a
    have h₁ := (h.const_add 1).log (show 1+a ≠ 0 by positivity)
    have h₂ := ((h.const_mul 2).const_sub 1).log
      (show 1-2*a ≠ 0 by intro he; apply hne; linarith)
    have h₃ := ((h.const_mul 2).const_add 3).log (show 3+2*a ≠ 0 by positivity)
    convert (((h₁.const_mul 4).fun_sub ((h.log ha.ne').const_mul 4)).fun_add
      (h₂.const_mul 2)).fun_sub (h₃.const_mul 2) using 1
    ring1
  · filter_upwards [eventually_gt_nhds ha, eventually_ne_nhds hne] with x hx hx'
    exact (rate_deriv_expanded hx hx').deriv

theorem rate_deriv_alpha : HasDerivAt rate 0 alpha := by
  have hp : 0 < 1-2*alpha := by linarith [alpha_lt_half]
  have ha := alpha_pos
  have h : |1-2*alpha| *(1+alpha)^2 / (alpha^2*(3+2*alpha)) = 1 := by
    rw [abs_of_pos hp, alpha_left, alpha_right, div_eq_one_iff_eq (by positivity)]
    ring1
  simpa only [h, log_one, mul_zero] using rate_deriv ha alpha_lt_half.ne

theorem rate_deriv2_alpha : HasDerivAt (deriv rate) (-24) alpha := by
  have ha := alpha_pos
  have hp : 0 < 1-2*alpha := by linarith [alpha_lt_half]
  convert rate_deriv2 ha alpha_lt_half.ne using 1
  have h := alpha_eq
  field_simp
  grind -linarith only

/-- The normalized quadratic term extends continuously across the maximum. -/
theorem peak_taylor :
    ∃ h : ℝ → ℝ, ContinuousAt h alpha ∧ h alpha = -12 ∧
      ∀ᶠ a in 𝓝 alpha, rate a = (a-alpha)^2 * h a := by
  have hd := (hasDerivAt_iff_tendsto_slope.mp rate_deriv2_alpha).div_const 2
  rw [slope_fun_def_field, show (-24:ℝ)/2 = -12 by norm_num] at hd
  simp only [rate_deriv_alpha.deriv, sub_zero, div_div] at hd
  have hlim : Tendsto (fun x => rate x / (x-alpha)^2) (𝓝[≠] alpha) (𝓝 (-12)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := deriv rate) (g' := fun x => (x-alpha)*2)
      ?_ ?_ ?_ ?_ ?_ hd
    · apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [eventually_gt_nhds alpha_pos, eventually_lt_nhds alpha_lt_half] with x hx hx'
      exact (rate_deriv hx hx'.ne).differentiableAt.hasDerivAt
    · refine Eventually.of_forall fun x => ?_
      simpa [mul_comm] using ((hasDerivAt_id' x).sub_const alpha).fun_pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)) (by norm_num)
    · simpa only [rate_alpha] using
        (rate_continuous.tendsto alpha).mono_left (nhdsWithin_le_nhds (s := {alpha}ᶜ))
    · simpa using (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 alpha) (𝓝 alpha)).sub_const alpha).pow 2).mono_left
        (nhdsWithin_le_nhds (s := {alpha}ᶜ))
  refine ⟨Function.update (fun a => rate a / (a-alpha)^2) alpha (-12),
    continuousAt_update_same.mpr hlim, Function.update_self .., Eventually.of_forall fun a => ?_⟩
  by_cases h : a = alpha
  · simp [h, rate_alpha]
  rw [Function.update_of_ne h, mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr h))]


/-- Before the cusp at 1/2 the sign of the log ratio is determined by
`1 - 2*a*(1+a)`, which changes sign at `alpha`. -/
private theorem ratio_difference {a : ℝ} (ha : a < 1/2) :
    |1-2*a| * (1+a)^2 - a^2*(3+2*a) = (1+2*a)*(1-2*a*(1+a)) := by
  rw [abs_of_pos (by linarith : 0 < 1-2*a)]
  ring1

theorem rate_increasing : StrictMonoOn rate (Icc 0 alpha) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) rate_continuous.continuousOn ?_
  rw [interior_Icc]
  intro a ha
  obtain ⟨ha₀, ha'⟩ := ha
  have hh := ha'.trans alpha_lt_half
  rw [(rate_deriv ha₀ hh.ne).deriv]
  refine mul_pos (by norm_num) (log_pos ((one_lt_div (by positivity)).mpr ?_))
  rw [← sub_pos, ratio_difference hh]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  calc
    2*a*(1+a) < 2*alpha*(1+alpha) := by gcongr
    _ = 1 := alpha_eq

private theorem rate_falling {a : ℝ} (ha : alpha < a) (hne : a ≠ 1/2) :
    deriv rate a < 0 := by
  have ha₀ := alpha_pos.trans ha
  have hp : 0 < |1-2*a| := abs_pos.mpr (by intro h; apply hne; linarith)
  rw [(rate_deriv ha₀ hne).deriv]
  refine mul_neg_of_pos_of_neg (by norm_num) (log_neg (by positivity)
    ((div_lt_one (by positivity)).mpr ?_))
  rcases hne.lt_or_gt with ha' | ha'
  · rw [← sub_neg, ratio_difference ha']
    refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ?_)
    calc
      1 = 2*alpha*(1+alpha) := alpha_eq.symm
      _ < 2*a*(1+a) := by have := alpha_pos; gcongr
  · rw [abs_of_neg (by linarith : 1-2*a < 0)]
    linarith only [show -(1-2*a)*(1+a)^2 = a^2*(3+2*a)-1 by ring]

/-- The two decreasing branches meet continuously at the cusp. -/
theorem rate_decreasing : StrictAntiOn rate (Ici alpha) := by
  have hl : StrictAntiOn rate (Icc alpha (1/2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) rate_continuous.continuousOn ?_
    rw [interior_Icc]
    exact fun _ h => rate_falling h.1 h.2.ne
  have hr : StrictAntiOn rate (Ici (1/2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) rate_continuous.continuousOn ?_
    rw [interior_Ici]
    exact fun _ h => rate_falling (alpha_lt_half.trans h) (ne_of_gt h)
  intro a ha b hb hab
  rcases le_or_gt b (1/2) with hb' | hb'
  · exact hl ⟨ha, hab.le.trans hb'⟩ ⟨hb, hb'⟩ hab
  rcases le_or_gt (1/2) a with ha' | ha'
  · exact hr ha' hb'.le hab
  exact (hr left_mem_Ici hb'.le hb').trans (hl ⟨ha, ha'.le⟩ ⟨alpha_lt_half.le, le_rfl⟩ ha')

/-- A single negative upper bound holds outside any neighborhood of the maximum,
including the unbounded right tail. -/
theorem rate_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 ≤ a → δ ≤ |a-alpha| → rate a ≤ -c := by
  let l := max 0 (alpha-δ)
  let r := alpha+δ
  have hl₀ : 0 ≤ l := le_max_left _ _
  have hl : l < alpha := max_lt alpha_pos (sub_lt_self _ hδ)
  have hr : alpha < r := lt_add_of_pos_right _ hδ
  have h₁ := rate_increasing ⟨hl₀, hl.le⟩ ⟨alpha_pos.le, le_rfl⟩ hl
  have h₂ := rate_decreasing left_mem_Ici hr.le hr
  rw [rate_alpha] at h₁ h₂
  refine ⟨-max (rate l) (rate r), neg_pos.mpr (max_lt h₁ h₂), ?_⟩
  intro a ha h
  rw [neg_neg]
  rcases le_abs.mp h with h | h
  · have hra : r ≤ a := by unfold r; linarith
    exact le_max_of_le_right (rate_decreasing.antitoneOn hr.le (hr.le.trans hra) hra)
  · have hal : a ≤ l := le_max_of_le_right (by linarith)
    exact le_max_of_le_left (rate_increasing.monotoneOn ⟨ha, hal.trans hl.le⟩ ⟨hl₀, hl.le⟩ hal)

end Sun524
