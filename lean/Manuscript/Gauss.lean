import Manuscript.GaussDefs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Analyticity and the Gauss equation

The recurrence implies a useful cancellation between adjacent coefficients
of the derivative. Multiplying by `v*(1-v)` therefore gives a series whose
derivative is exactly `5/36 * H`.
-/

noncomputable section
open Filter Topology
namespace Sun518.MS

theorem gaussCoeff_zero : gaussCoeff 0 = 1 := by simp [gaussCoeff, rising]

private theorem rising_pos (n : ℕ) (a : ℝ) (ha : 0 < a) : 0 < rising a n :=
    Finset.prod_pos fun k _ => by positivity

theorem gaussCoeff_pos (n : ℕ) : 0 < gaussCoeff n :=
  mul_pos (div_pos (rising_pos n _ (by norm_num)) (rising_pos n _ (by norm_num)))
    (div_pos (rising_pos n _ (by norm_num)) (rising_pos n _ (by norm_num)))

theorem gaussCoeff_le_one (n : ℕ) : gaussCoeff n ≤ 1 := by
  have h (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : rising a n / rising 1 n ≤ 1 :=
    (div_le_one (rising_pos n _ one_pos)).2
      (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by gcongr)
  exact (mul_le_of_le_one_right (div_pos (rising_pos n _ (by norm_num))
    (rising_pos n _ one_pos)).le (h _ (by norm_num) (by norm_num))).trans
    (h _ (by norm_num) (by norm_num))

open FormalMultilinearSeries in
private theorem H_eq : H = ofScalarsSum gaussCoeff :=
  (ofScalarsSum_eq_tsum gaussCoeff).symm

open FormalMultilinearSeries in
theorem H_analytic (v : ℝ) (hv : |v| < 1) : AnalyticAt ℝ H v := by
  have hr : 1 ≤ (ofScalars ℝ gaussCoeff).radius := by
    simpa using (ofScalars ℝ gaussCoeff).le_radius_of_bound (r := 1) 1
      (fun n => by simpa [ofScalars_norm, Real.norm_of_nonneg (gaussCoeff_pos n).le]
        using gaussCoeff_le_one n)
  rw [H_eq, ofScalarsSum]
  refine ((ofScalars ℝ gaussCoeff).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one hr)).analyticAt_of_mem ?_
  simpa [EMetric.mem_ball, edist_dist, Real.norm_eq_abs] using
    lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hv) hr

theorem H_zero : H 0 = 1 := by simp [H_eq, gaussCoeff_zero]

theorem H_sum (v : ℝ) (hv : |v| < 1) : HasSum (fun n => gaussCoeff n * v^n) (H v) := by
  refine (Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg _) hv)
    (fun n => ?_)).hasSum
  simpa [norm_mul, norm_pow, Real.norm_of_nonneg (gaussCoeff_pos n).le, Real.norm_eq_abs,
    abs_of_pos (gaussCoeff_pos n)] using
    mul_le_of_le_one_left (pow_nonneg (abs_nonneg v) n) (gaussCoeff_le_one n)

theorem H_pos (v : ℝ) (hv : 0 < v) (hv' : v < 1) : 0 < H v :=
  (H_sum v (by rwa [abs_of_pos hv])).summable.tsum_pos
    (fun n => (mul_pos (gaussCoeff_pos n) (pow_pos hv _)).le) 0
    (mul_pos (gaussCoeff_pos _) (pow_pos hv _))

/-- Coefficients of the series for `v * deriv H v`. -/
def gaussD (n : ℕ) := (n:ℝ) * gaussCoeff n

theorem gaussD_step (n : ℕ) :
    (gaussD (n+1)-gaussD n)*((n:ℝ)+1) = 5/36 * gaussCoeff n := by
  simp only [gaussD, gaussCoeff, rising, Nat.cast_succ, Finset.prod_range_succ]
  field_simp
  ring

private theorem summable_succ_pow (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1) * r^n) := by
  simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1
    (r := r) (by rwa [Real.norm_of_nonneg hr])).add (summable_geometric_of_lt_one hr hr'))

private theorem sum_deriv (a d : ℕ → ℝ) (h : ∀ n, a n * ((n:ℝ)+1) = d n)
    (hb : ∀ n, ‖d n‖ ≤ (n:ℝ)+1) (v : ℝ) (hv : |v| < 1) :
    Summable (fun n => d n * v^n) ∧
      HasDerivAt (fun x : ℝ => ∑' n, a n * x^(n+1)) (∑' n, d n * v^n) v := by
  obtain ⟨r, hr, hr'⟩ := exists_between hv
  have hs := summable_succ_pow r ((abs_nonneg _).trans hr.le) hr'
  have he (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-r) r) :
      ‖d n * x^n‖ ≤ ((n:ℝ)+1) * r^n :=
    norm_mul_le_of_le (hb n) ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg x) (by simpa using (abs_lt.mpr hx).le) n))
  refine ⟨Summable.of_norm_bounded hs (fun n => he n v (abs_lt.mp hr)),
    hasDerivAt_tsum_of_isPreconnected (g := fun n x => a n * x^(n+1))
      (g' := fun n x => d n * x^n) (y₀ := 0) hs isOpen_Ioo isPreconnected_Ioo
      ?_ he (by constructor <;> linarith [abs_nonneg v]) (by simp [summable_zero]) (abs_lt.mp hr)⟩
  exact fun n y _ => by
    simpa only [Nat.cast_succ, Nat.add_sub_cancel, ← mul_assoc, h] using
      (hasDerivAt_pow (n+1) y).const_mul (a n)

theorem H_deriv_sum (v : ℝ) (hv : |v| < 1) :
    HasSum (fun n => gaussD (n+1) * v^n) (deriv H v) := by
  have hb (n : ℕ) : ‖gaussD (n+1)‖ ≤ (n:ℝ)+1 := by
    rw [gaussD, Nat.cast_succ, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (gaussCoeff_pos _).le)]
    exact mul_le_of_le_one_right (by positivity) (gaussCoeff_le_one _)
  obtain ⟨hs, hd⟩ := sum_deriv (fun n => gaussCoeff (n+1)) (fun n => gaussD (n+1))
    (fun n => by simp [gaussD, mul_comm]) hb v hv
  suffices h : HasDerivAt H (∑' n, gaussD (n+1)*v^n) v from h.deriv.symm ▸ hs.hasSum
  refine (hd.const_add 1).congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with x hx
  simpa [gaussCoeff_zero] using (H_sum x hx).summable.tsum_eq_zero_add

theorem H_deriv_diff (v : ℝ) (hv : |v| < 1) :
    HasSum (fun n => (gaussD (n+1)-gaussD n)*v^n) ((1-v)*deriv H v) := by
  have h := H_deriv_sum v hv
  have h' : HasSum (fun n => gaussD n * v^n) (v * deriv H v) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [show gaussD 0 = 0 by simp [gaussD], pow_succ, mul_assoc, mul_comm, mul_left_comm]
      using h.mul_left v
  simpa only [sub_mul, one_mul] using h.sub h'

theorem H_ode (v : ℝ) (hv : |v| < 1) :
    v*(1-v)*deriv (deriv H) v + (1-2*v)*deriv H v - 5/36*H v = 0 := by
  have hb (n : ℕ) : ‖5/36 * gaussCoeff n‖ ≤ (n:ℝ)+1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (gaussCoeff_pos _).le)]
    linarith [gaussCoeff_le_one n, Nat.cast_nonneg (α := ℝ) n]
  have hd := (sum_deriv (fun n => gaussD (n+1)-gaussD n) (fun n => 5/36*gaussCoeff n)
    gaussD_step hb v hv).2
  simp only [mul_assoc, tsum_mul_left, (H_sum v hv).tsum_eq] at hd
  have hd' : HasDerivAt (fun x => x*(1-x)*deriv H x) (5/36*H v) v := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with x hx
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      ((H_deriv_diff x hx).mul_left x).tsum_eq.symm
  have he := hd'.unique (((hasDerivAt_id' v).fun_mul ((hasDerivAt_id' v).const_sub 1)).fun_mul
    (H_analytic v hv).deriv.differentiableAt.hasDerivAt)
  linear_combination -he

end Sun518.MS
