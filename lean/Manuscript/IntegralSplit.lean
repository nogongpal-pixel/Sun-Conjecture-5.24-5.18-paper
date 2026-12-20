import Manuscript.TriangleIntegral
import Manuscript.LogPhi
import Manuscript.LogCorrection

/-! # Integrating the two branch estimates

The pointwise remainder on the decreasing branch includes a factor
`sqrt (p h)`. A primitive for the weighted logarithmic derivative gives
a bound for its integral independent of the truncation endpoint.
-/

noncomputable section
open Filter Topology Asymptotics intervalIntegral Set
open MeasureTheory (volume)
namespace Sun518.MS

private def kernel (t h : ℝ) := Real.exp (t*L (p h)) * lp h
private def actual (t h : ℝ) := kernel t h * M h * F t (r h)
private def approx (f : ℝ → ℝ) (t h : ℝ) := kernel t h * f (p h)

private theorem ker_cont (t h : ℝ) (hh : 64 ≤ h) :
    ContinuousAt (kernel t) h :=
  ((continuousAt_const.mul (((p_deriv h hh).continuousAt.div_const 1728).log
    (div_ne_zero (p_pos h hh).ne' (by norm_num)))).rexp).mul (lp_cont h hh)

private theorem branch_sub {a b : ℝ} (ha : 64 ≤ a) (hab : a ≤ b) (t : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 1)) :
    IntervalIntegrable (approx f t) volume a b ∧
    (∫ h in a..b, approx f t h) = ∫ q in p a..p b, density t q * f q := by
  have h₀ (h : ℝ) (hh : h ∈ uIcc a b) : 64 ≤ h :=
    ha.trans ((uIcc_of_le hab ▸ hh : h ∈ Icc a b).1)
  have hp : MapsTo p (uIcc a b) (Ioc 0 1) :=
    fun h hh => ⟨p_pos h (h₀ h hh), p_le_one h (h₀ h hh)⟩
  have hc : ContinuousOn p (uIcc a b) :=
    fun h hh => (p_deriv h (h₀ h hh)).continuousAt.continuousWithinAt
  refine ⟨((show ContinuousOn (kernel t) (uIcc a b) from
    fun h hh => (ker_cont t h (h₀ h hh)).continuousWithinAt).mul
    (hf.comp hc hp)).intervalIntegrable, ?_⟩
  have hd : ContinuousOn (density t) (Ioc 0 1) :=
    fun q hq => ((continuousAt_const.mul ((continuousAt_id.div_const 1728).log
      (div_ne_zero hq.1.ne' (by norm_num)))).rexp.div continuousAt_id hq.1.ne').continuousWithinAt
  refine Eq.trans (integral_congr ?_)
    (integral_comp_mul_deriv' (fun h hh => p_deriv h (h₀ h hh))
      ((show ContinuousOn lp (uIcc a b) from
        fun h hh => (lp_cont h (h₀ h hh)).continuousWithinAt).mul hc)
      ((hd.mul hf).mono hp.image_subset))
  intro h hh
  simp only [approx, kernel, Function.comp_apply, density]
  field_simp [(p_pos h (h₀ h hh)).ne']

private theorem branch_error {a b t C : ℝ} (ha : 64 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hg : IntervalIntegrable (fun h => |lp h| * g h) volume a b)
    (he : ∀ h, a ≤ h → h ≤ b → |M h * F t (r h) - f (p h)| ≤ C * g h) :
    ‖(∫ h in a..b, actual t h) - (∫ q in p a..p b, density t q * f q)‖ ≤
      C * ∫ h in a..b, |lp h| * g h := by
  have hI : IntervalIntegrable (actual t) volume a b := intervalIntegrable_F_r t a b ht ha hab
  obtain ⟨happ, happEq⟩ := branch_sub ha hab t hf
  rw [← happEq, ← integral_sub hI happ, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hab (Eventually.of_forall fun h hh => ?_) (hg.const_mul C)
  have h₀ := ha.trans hh.1.le
  have hexp : Real.exp (t*L (p h)) ≤ 1 := by
    simpa only [w_zero t _ ht.le (p_pos h h₀), pow_zero] using
      weight_le_pow ht.le (p_pos h h₀) (p_le_one h h₀) 0
  rw [actual, approx, mul_assoc, ← mul_sub, kernel, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm C]
  exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hexp)
    (he h hh.1.le hh.2) (abs_nonneg _) (abs_nonneg _)

private theorem h₅ : (64:ℝ) ≤ 512 := by norm_num

private theorem sqrt_int {H : ℝ} (hH : 512 ≤ H) :
    IntervalIntegrable (fun h => |lp h| * Real.sqrt (p h)) volume 512 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  exact fun h hh => ((lp_cont h (h₅.trans hh.1)).abs.mul
    (p_deriv h (h₅.trans hh.1)).continuousAt.sqrt).continuousWithinAt

private theorem sqrt_bound {H : ℝ} (hH : 512 ≤ H) :
    (∫ h in (512:ℝ)..H, |lp h| * Real.sqrt (p h)) ≤ 2 := by
  have hd (h : ℝ) (hh : h ∈ uIcc 512 H) :
      HasDerivAt (fun z => -2 * Real.sqrt (p z)) (|lp h| * Real.sqrt (p h)) h := by
    rw [uIcc_of_le hH] at hh
    have hp := p_pos h (h₅.trans hh.1)
    refine (((p_deriv h (h₅.trans hh.1)).sqrt hp.ne').const_mul (-2)).congr_deriv ?_
    have hpos : 0 < h := lt_of_lt_of_le (by norm_num) hh.1
    rw [abs_of_nonpos (show lp h ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.1) (by positivity))]
    field_simp
    rw [Real.sq_sqrt hp.le]
  rw [integral_eq_sub_of_hasDerivAt hd (sqrt_int hH), p512, Real.sqrt_one]
  linarith [Real.sqrt_nonneg (p H)]

private theorem Xcont (t : ℝ) : ContinuousOn (X t) (Ioc 0 1) :=
  (((phi_cont 2).div_const _).add (continuousOn_const.mul (phi_cont 1))).add
    (continuousOn_const.mul (phi_cont 0))

private theorem Ycont (t : ℝ) : ContinuousOn (Y t) (Ioc 0 1) :=
  ((phi_cont 0).add (continuousOn_const.mul (phi_cont 1))).add
    (continuousOn_const.mul (phi_cont 2))

private theorem cCont (t : ℝ) : ContinuousOn (correction t) (Ioc 0 1) := by
  have hl : ContinuousOn L (Ioc 0 1) :=
    fun _ hq => ((continuousAt_id.div_const 1728).log
      (div_ne_zero hq.1.ne' (by norm_num))).continuousWithinAt
  unfold correction
  fun_prop

private def firstK : ℝ := ∫ h in (64:ℝ)..512, |lp h| * (1:ℝ)

private theorem finite_bound {t H C D : ℝ} (ht : 0 < t) (hH : 512 ≤ H) (hD : 0 < D)
    (h₁ : ∀ h : ℝ, 64 ≤ h → h ≤ 512 → |M h * F t (r h) - X t (p h)| ≤ C * t^3)
    (h₂ : ∀ h : ℝ, 512 ≤ h →
      |M h * F t (r h) - Y t (p h) - correction t (p h)| ≤ D * t^3 * Real.sqrt (p h)) :
    ‖(∫ h in (64:ℝ)..H, actual t h) - ((∫ q in u..1, density t q * X t q)
      + (∫ q in (1:ℝ)..p H, density t q * (Y t q + correction t q)))‖ ≤
      (C*firstK + D*2) * t^3 := by
  have hA := branch_error (g := fun _ => 1) (C := C*t^3) le_rfl h₅ ht (Xcont t)
    (by simpa only [pow_zero] using lp_integrable 64 512 le_rfl h₅ 0)
    (fun h hh hh' => by simpa only [mul_one] using h₁ h hh hh')
  have hB := branch_error (g := fun h => Real.sqrt (p h)) (C := D*t^3) h₅ hH ht
    ((Ycont t).add (cCont t)) (sqrt_int hH)
    (fun h hh _ => by simpa only [sub_add_eq_sub_sub] using h₂ h hh)
  simp only [p64, p512] at hA hB
  rw [← integral_add_adjacent_intervals
    (show IntervalIntegrable (actual t) volume 64 512 from intervalIntegrable_F_r t 64 512 ht le_rfl h₅)
    (intervalIntegrable_F_r t 512 H ht h₅ hH), add_sub_add_comm]
  refine (norm_add_le_of_le hA (hB.trans
    (mul_le_mul_of_nonneg_left (sqrt_bound hH) (by positivity)))).trans_eq ?_
  rw [firstK, add_mul, mul_right_comm C, mul_right_comm D]

private theorem limit_Y {t : ℝ} (ht : 0 < t)
    (hY : IntervalIntegrable (fun q => density t q * Y t q) volume 0 1) :
    Tendsto (fun H => ∫ q in (1:ℝ)..p H, density t q * (Y t q + correction t q))
      atTop (𝓝 ((∫ q in (1:ℝ)..0, density t q * Y t q)
      + (∫ q in (1:ℝ)..0, density t q * correction t q))) := by
  have hp : Tendsto p atTop (𝓝[uIcc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_p, ?_⟩
    exact (eventually_ge_atTop 64).mono fun x hx =>
      (uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)).symm ▸ (show p x ∈ Icc 0 1 from ⟨(p_pos x hx).le, p_le_one x hx⟩)
  have h := (continuousOn_primitive_interval' (hY.add (correction_integrable ht))
    right_mem_uIcc 0 left_mem_uIcc).tendsto.comp hp
  simpa only [Function.comp_def, mul_add, integral_add hY.symm (correction_integrable ht).symm]
    using h

/-- Split the integral at the turning point and integrate both uniform
Taylor estimates, retaining the endpoint correction on the second branch. -/
theorem «split»
    (uniform_first : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 →
      ∀ h : ℝ, 64 ≤ h → h ≤ 512 → |M h * F t (r h) - X t (p h)| ≤ C * t^3)
    (uniform_second : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 →
      ∀ h : ℝ, 512 ≤ h →
        |M h * F t (r h) - Y t (p h) - correction t (p h)| ≤ C * t^3 * Real.sqrt (p h)) :
    (fun t => S t / (375 * J t^2) - (edge t t/2 + t^3 * ((∫ q in u..1, density t q * X t q)
      + (∫ q in (1:ℝ)..0, density t q * Y t q)
      + (∫ q in (1:ℝ)..0, density t q * correction t q)))) =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
  obtain ⟨C, _, hC⟩ := uniform_first
  obtain ⟨D, hD₀, hD⟩ := uniform_second
  apply IsBigO.of_bound (C*firstK + D*2)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with t ht ht'
  change 0 < t at ht
  have hi : Tendsto (fun H => edge t t/2 + t^3 * ∫ h in (64:ℝ)..H, actual t h)
      atTop (𝓝 (S t / (375 * J t^2))) := by
    rw [triangle_identity t ht]
    exact ((tail_limit t ht).const_mul (t^3)).const_add (edge t t/2)
  have ha := (((limit_Y ht (Y_integrable ht)).const_add
    (∫ q in u..1, density t q * X t q)).const_mul (t^3)).const_add (edge t t/2)
  rw [add_assoc (∫ q in u..1, density t q * X t q)]
  refine le_of_tendsto (hi.sub ha).norm ((eventually_ge_atTop 512).mono fun H hH => ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.le 3),
    Real.norm_of_nonneg (pow_nonneg ht.le 6)]
  refine (mul_le_mul_of_nonneg_left
    (finite_bound ht hH hD₀ (hC t ht ht') (hD t ht ht')) (by positivity)).trans_eq ?_
  ring

end Sun518.MS
