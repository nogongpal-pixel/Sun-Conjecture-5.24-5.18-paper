import Manuscript.EnergyDefs
import Manuscript.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The beta integral in the variable U

Sum the nonnegative beta integrands on the unit interval, then
substitute the parameter of Section 3 in the complete series.
-/

noncomputable section
open Filter Topology Set intervalIntegral
open MeasureTheory (volume)
namespace Sun518.MS

theorem up_cont (h : ℝ) (hh : 64 ≤ h) : ContinuousAt Up h := by
  have : 0 < h := by linarith
  have hm := M_pos h hh
  unfold Up
  exact (by fun_prop : ContinuousAt (fun x : ℝ => 200 * (x+64)) h).div
    (((M_deriv h hh).continuousAt.mul (by fun_prop)).mul (by fun_prop)) (by positivity)

def betaTerm (t : ℝ) (n : ℕ) (v : ℝ) :=
  b t n ^ 2 * Q (n+t) * (rho * (1-v^2)^3)^((n:ℝ)+t)

def betaSeries (t v : ℝ) := ∑' n, betaTerm t n v

private theorem beta_majorant (t : ℝ) :
    Summable (fun n : ℕ => (1/2:ℝ)^n * Q (n+t)) := by
  have hs (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (r := (1/2:ℝ)) (by norm_num)
  refine ((((hs 3).mul_left 3192).add ((hs 2).mul_left (9576*t+1288))).add
    ((hs 1).mul_left (9576*t^2+2576*t+180)) |>.add ((hs 0).mul_left (Q t))).congr fun n => ?_
  unfold Q P
  ring

private theorem beta_cont (t : ℝ) (ht : 0 < t) (n : ℕ) : Continuous (betaTerm t n) :=
  continuous_const.mul
    ((show Continuous (fun v : ℝ => rho * (1-v^2)^3) by fun_prop).rpow_const
      fun _ => Or.inr (by positivity))

private theorem beta_base {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    rho * (1-v^2)^3 ∈ Icc (0:ℝ) (1/2) := by
  have h := sub_nonneg.mpr (pow_le_one₀ (n := 2) hv.1 hv.2)
  exact ⟨mul_nonneg (by norm_num [rho]) (pow_nonneg h _),
    (mul_le_of_le_one_right (by norm_num [rho] : 0 ≤ rho)
      (pow_le_one₀ h (sub_le_self _ (sq_nonneg v)))).trans (by norm_num [rho])⟩

private theorem beta_nonneg (t : ℝ) (ht : 0 < t) (n : ℕ) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ betaTerm t n v :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (by unfold Q P; positivity))
    (Real.rpow_nonneg (beta_base hv).1 _)

private theorem beta_bound (t : ℝ) (ht : 0 < t) (n : ℕ) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖betaTerm t n v‖ ≤ (1/2:ℝ)^n * Q (n+t) := by
  rw [Real.norm_of_nonneg (beta_nonneg t ht n v hv), betaTerm, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left
    (Real.rpow_nonneg (beta_base hv).1 _)
    (pow_le_one₀ (b_pos t ht.le n).le (b_le_one t ht.le n))).trans
      ((Real.rpow_le_rpow (beta_base hv).1 (beta_base hv).2 (by positivity)).trans ?_))
    (by unfold Q P; positivity)
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (le_add_of_nonneg_right ht.le)).trans_eq (Real.rpow_natCast _ _)

theorem beta_summable (t : ℝ) (ht : 0 < t) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    Summable (fun n => betaTerm t n v) :=
  Summable.of_norm_bounded (beta_majorant t) fun n => beta_bound t ht n v hv

theorem betaSeries_cont (t : ℝ) (ht : 0 < t) : ContinuousOn (betaSeries t) (Icc 0 1) :=
  continuousOn_tsum (f := betaTerm t) (fun n => (beta_cont t ht n).continuousOn)
    (beta_majorant t) (beta_bound t ht)

/-- The summed beta integral, in the original variable U. -/
theorem radial_U (t : ℝ) (ht : 0 < t) :
    S t / J t^2 = ∫ v in (0:ℝ)..1, betaSeries t v := by
  have h (n : ℕ) : (∫ v in Ioc (0:ℝ) 1, betaTerm t n v ∂volume) = g (n+t) / J t^2 := by
    rw [← integral_of_le zero_le_one]
    exact radial_term t ht.le n
  rw [S, ← tsum_div_const, integral_of_le zero_le_one]
  refine (tsum_congr (fun n => (h n).symm)).trans
    (MeasureTheory.integral_tsum_of_summable_integral_norm (F := betaTerm t)
      (fun n => ((beta_cont t ht n).intervalIntegrable 0 1).1) ?_)
  exact ((summable_g_nonneg t ht.le).div_const (J t^2)).congr fun n =>
    (h n).symm.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      fun v hv => (Real.norm_of_nonneg (beta_nonneg t ht n v ⟨hv.1.le,hv.2⟩)).symm)

private theorem beta_at_U (t h : ℝ) (hh : 64 ≤ h) :
    betaSeries t (U h) = radial t h := by
  refine tsum_congr fun n => ?_
  rw [betaTerm, radialTerm, rp_eq h hh, mul_right_comm]

theorem radial_substitution (t : ℝ) (ht : 0 < t) (H : ℝ) (hH : 64 ≤ H) :
    (∫ v in (0:ℝ)..U H, betaSeries t v) = ∫ h in (64:ℝ)..H, Up h * radial t h := by
  have ha (h : ℝ) (hh : h ∈ uIcc 64 H) : 64 ≤ h := ((uIcc_of_le hH ▸ hh : h ∈ Icc 64 H).1)
  have hu : MapsTo U (uIcc 64 H) (Icc 0 1) :=
    fun h hh => ⟨U_nonneg h (ha h hh), (U_lt_one h (ha h hh)).le⟩
  rw [← U64, ← integral_comp_mul_deriv' (fun h hh => U_deriv h (ha h hh))
    (fun h hh => (up_cont h (ha h hh)).continuousWithinAt)
    ((betaSeries_cont t ht).mono hu.image_subset)]
  exact integral_congr fun h hh => by
    rw [Function.comp_apply, beta_at_U t h (ha h hh), mul_comm]

/-- Passage from the summed beta integral to the full radial term
on the half-line. -/
theorem radial_from_U (t : ℝ) (ht : 0 < t) :
    Tendsto (fun H => ∫ h in (64:ℝ)..H, Up h * radial t h) atTop (𝓝 (S t / J t^2)) := by
  have hint : IntervalIntegrable (betaSeries t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using betaSeries_cont t ht
  have hu : Tendsto U atTop (𝓝[uIcc 0 1] 1) := by
    rw [uIcc_of_le zero_le_one]
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_U, (eventually_ge_atTop 64).mono
      fun h hh => ⟨U_nonneg h hh, (U_lt_one h hh).le⟩⟩
  rw [radial_U t ht]
  exact ((continuousOn_primitive_interval' hint left_mem_uIcc 1 right_mem_uIcc).tendsto.comp hu).congr'
    ((eventually_ge_atTop 64).mono (radial_substitution t ht))

end Sun518.MS
