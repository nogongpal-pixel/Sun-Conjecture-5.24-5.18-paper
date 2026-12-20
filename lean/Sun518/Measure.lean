import Sun518.Beta
import Sun518.Geometry
import Sun524.RealStirling
import Sun524.KLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The radial integral and the scale of the coefficients

Transport the beta integral to the half-line by `U`, then evaluate the
large-index factor in the boundary terms using the real Stirling estimates.
-/

open Filter Topology Real Set MeasureTheory

namespace Sun518

/-- The integral for a single diagonal entry after changing variables. -/
theorem radial_h (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun H => ∫ h in (64:ℝ)..H,
      Up h * (b t n ^ 2 * (r h * p h) ^ ((n:ℝ) + t) * Q (n+t)))
      atTop (𝓝 (g (n+t) / J t ^ 2)) := by
  let f : ℝ → ℝ := fun v => b t n ^ 2 * Q (n+t) * (rho * (1-v^2)^3)^((n:ℝ)+t)
  have hc : Continuous f := continuous_const.mul
    ((show Continuous (fun v : ℝ => rho * (1-v^2)^3) by fun_prop).rpow_const
      fun _ => Or.inr (by positivity))
  have hI : Continuous fun s => ∫ v in (0:ℝ)..s, f v :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  rw [← radial_term t ht n]
  refine ((hI.tendsto 1).comp tendsto_U).congr' ?_
  filter_upwards [eventually_ge_atTop (64:ℝ)] with H hH
  have hd (h : ℝ) (hh : h ∈ uIcc 64 H) : 64 ≤ h := by
    rw [uIcc_of_le hH] at hh
    exact hh.1
  have hUp : ContinuousOn Up (uIcc 64 H) := by
    intro h hh
    have hh' := hd h hh
    have hp : 0 < h := by linarith
    have hm := M_pos h hh'
    have hmc := (M_deriv h hh').continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold Up
    exact (by fun_prop : ContinuousAt (fun x : ℝ => 200*(x+64)) h).div
      ((hmc.mul (by fun_prop)).mul (by fun_prop)) (by positivity)
  change (∫ v in (0:ℝ)..U H, f v) = _
  rw [← U64, ← intervalIntegral.integral_comp_mul_deriv
    (fun h hh => U_deriv h (hd h hh)) hUp hc]
  apply intervalIntegral.integral_congr
  intro h hh
  dsimp only [Function.comp_apply, f]
  rw [rp_eq h (hd h hh)]
  ring

private theorem a_duplication (x : ℝ) (hx : 0 < x) :
    a x = Gamma (3*x+1/2) / (3^(3*x) * √π * Gamma (x+1)^3) := by
  have h := Gamma_mul_Gamma_add_half (3*x+1/2)
  rw [show 3*x+1/2+1/2 = 3*x+1 by ring, show 2*(3*x+1/2) = 6*x+1 by ring,
    show 1-(6*x+1) = -(6*x) by ring, rpow_neg (by norm_num)] at h
  have hp : (1728:ℝ)^x = 2^(6*x) * 3^(3*x) := by
    rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      ← mul_rpow (by positivity) (by positivity)]
    norm_num
  unfold a
  rw [hp]
  field_simp at h ⊢
  exact h.symm

private theorem a_weight (x : ℝ) (hx : 0 < x) :
    (√x)^3 * a x =
      Sun524.weight (3*x) / (Sun524.weight x ^ 3 * √π) *
        (√x * Gamma (x+1/2) / Gamma (x+1))^3 := by
  have he : exp (3*x * log (3*x) - 3*x) = 3^(3*x) * exp (x * log x - x)^3 := by
    rw [log_mul (by norm_num) hx.ne', rpow_def_of_pos (by norm_num),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
    ring
  rw [a_duplication x hx, Sun524.weight, Sun524.weight, he]
  field_simp

private theorem a_weight_top :
    Tendsto (fun x : ℝ => (√x)^3 * a x) atTop (𝓝 (1/(2*π*√π))) := by
  have h₁ := Sun524.weight_limit_top
  have h₃ := h₁.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have h := (h₃.div ((h₁.pow 3).mul_const (√π)) (by positivity)).mul
    (Sun524.gamma_half_limit.pow 3)
  rw [one_pow, mul_one, pow_succ, sq_sqrt (by positivity)] at h
  have hC : √(2*π) / (2*π * √(2*π) * √π) = 1/(2*π*√π) := by field_simp
  rw [hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (a_weight x hx).symm

theorem a_weight_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ((n:ℝ)+t)^2 * a (n+t) / Real.sqrt n)
      atTop (𝓝 (1/(2*Real.pi*Real.sqrt Real.pi))) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (a_weight_top.comp (tendsto_atTop_add_const_right atTop t hn)).mul
    (((hn.const_div_atTop t).const_add 1).sqrt)
  rw [add_zero, sqrt_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
  dsimp only [Function.comp_apply]
  rw [show 1+t/(n:ℝ) = ((n:ℝ)+t)/n by field_simp, sqrt_div (by positivity)]
  field_simp
  rw [show 4 = 2*2 by norm_num, pow_mul, sq_sqrt (by positivity)]

private theorem ratio_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    A x / (x+1)^3 ≤ A y / (y+1)^3 := by
  have hy := hx.trans h
  have h₁ (z : ℝ) (hz : z ≤ 1) : (x+z)/(x+1) ≤ (y+z)/(y+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]
  have hA (z : ℝ) : A z / (z+1)^3 =
      (z+1/6)/(z+1) * ((z+1/2)/(z+1)) * ((z+5/6)/(z+1)) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    unfold A
    ring
  rw [hA, hA]
  exact mul_le_mul (mul_le_mul (h₁ _ (by norm_num)) (h₁ _ (by norm_num))
    (by positivity) (by positivity)) (h₁ _ (by norm_num)) (by positivity) (by positivity)

private theorem a_step (x : ℝ) (hx : 0 ≤ x) :
    a (x+1) = A x / (x+1)^3 * a x := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, a_recurrence x hx]

/-- The ratio of two translates increases with the integer index.
Their normalized limits coincide by Stirling, so the initial ratio is at most one. -/
theorem antitoneOn_a : AntitoneOn a (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hr (n : ℕ) : a (n+x) * a y ≤ a (n+y) * a x := by
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      rw [Nat.cast_succ, add_right_comm (n:ℝ) 1 x, add_right_comm (n:ℝ) 1 y,
        a_step _ (by positivity), a_step ((n:ℝ)+y) (by positivity), mul_assoc, mul_assoc _ _ (a x)]
      exact mul_le_mul (ratio_mono (by positivity) (add_le_add_left h _)) ih
        (mul_nonneg (a_pos _ (by positivity)).le (a_pos y hy).le) (by unfold A; positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/(2*π*√π))
  refine le_of_tendsto_of_tendsto ((a_weight_limit x hx).mul_const (a y))
    ((a_weight_limit y hy).mul_const (a x)) ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_assoc _ _ (a x)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 2) (hr n)
    (mul_nonneg (a_pos _ (by positivity)).le (a_pos y hy).le) (by positivity)

theorem a_diff_bound (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a (n:ℝ) - 3/(n:ℝ)*a n ≤ a (n+t) ∧ a (n+t) ≤ a n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnt : (n:ℝ)+t ∈ Ici (0:ℝ) := show 0 ≤ (n:ℝ)+t by positivity
  refine ⟨le_trans ?_ (antitoneOn_a hnt (show 0 ≤ (n:ℝ)+1 by positivity)
    (add_le_add_left ht' _)), antitoneOn_a hn'.le hnt (le_add_of_nonneg_right ht)⟩
  rw [a_step _ hn'.le, ← one_sub_mul]
  apply mul_le_mul_of_nonneg_right _ (a_pos _ hn'.le).le
  unfold A
  field_simp
  nlinarith [pow_nonneg hn'.le 3]

end Sun518
