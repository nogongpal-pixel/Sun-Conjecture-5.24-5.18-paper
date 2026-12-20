import Sun524.Weights
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Stirling's formula with a half-unit shift

Write `y = n + 1/2 + s` with `0 ≤ s ≤ 1`. Log-convexity controls the
change of `log Γ` from `n + 1` to `y + 1/2`, and the tangent inequality for
the logarithm controls the change of `y log y - y`. Their linear terms
cancel up to the half-logarithm in Stirling's formula for the factorial.
-/

namespace Sun524

open Filter Real Stirling
open scoped Topology

private theorem log_slope {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (log v - log u) * u ≤ v - u := by
  rw [← log_div hv.ne' hu.ne']
  refine (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hv hu)) hu.le).trans ?_
  rw [sub_mul, div_mul_cancel₀ _ hu.ne', one_mul]

private theorem log_gamma_step {u : ℝ} (hu : 0 < u) :
    (log ∘ Gamma) (u + 1) = (log ∘ Gamma) u + log u := by
  rw [Function.comp_apply, Function.comp_apply, Gamma_add_one hu.ne',
    log_mul hu.ne' (Gamma_pos_of_pos hu).ne', add_comm]

/-- Interpolate the logarithm of the factorial with an error of at most `1/n`. -/
private theorem interpolate_gamma (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    log (n.factorial : ℝ) + s * log n ≤ log (Gamma (n + 1 + s)) ∧
    log (Gamma (n + 1 + s)) ≤ log (n.factorial : ℝ) + s * log n + 1 / n := by
  have hn' : 0 < (n : ℝ) := by positivity
  rcases hs.eq_or_lt with h | h
  · subst s
    simp [Gamma_nat_eq_factorial]
  have hlo := BohrMollerup.f_add_nat_ge convexOn_log_Gamma (@log_gamma_step)
    (show 2 ≤ n+1 by omega) h
  have hhi := BohrMollerup.f_add_nat_le convexOn_log_Gamma (@log_gamma_step)
    (Nat.succ_ne_zero n) h hs'
  simp only [Function.comp_apply, Nat.cast_succ, add_sub_cancel_right, Gamma_nat_eq_factorial]
    at hlo hhi
  refine ⟨hlo, hhi.trans ?_⟩
  have hlog : log (n + 1 : ℝ) - log n ≤ 1 / n := by
    rw [le_div_iff₀ hn']
    simpa using log_slope hn' (show 0 < (n : ℝ) + 1 by positivity)
  have hmul : s * (log (n + 1 : ℝ) - log n) ≤ 1 / n :=
    (mul_le_mul_of_nonneg_left hlog hs).trans (mul_le_of_le_one_left (by positivity) hs')
  linarith

/-- The error in the linear approximation of `y log y - y` on a short interval. -/
private theorem interpolate_main (u y : ℝ) (hu : 0 < u) (hy : u ≤ y) (hy' : y ≤ u + 2) :
    (u * log u - u) + (y-u) * log u ≤ y * log y - y ∧
    y * log y - y ≤ (u * log u - u) + (y-u) * log u + 4 / u := by
  have h : 0 < y := hu.trans_le hy
  have hi := log_slope hu h
  have hlog : log y - log u ≤ 2 / u := (le_div_iff₀ hu).mpr (by linarith)
  have hmul : (y-u) * (log y - log u) ≤ 4/u := by
    calc
      _ ≤ (y-u) * (2/u) := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hy)
      _ ≤ 2 * (2/u) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  constructor
  · linarith [log_slope h hu]
  · linarith

private theorem log_weight_bounds (n : ℕ) (hn : 0 < n) (y : ℝ)
    (hlo : (n : ℝ) ≤ y - 1/2) (hhi : y - 1/2 < n + 1) :
    log (stirlingSeq n) + log 2 / 2 - 4 / n ≤ log (weight y) ∧
    log (weight y) ≤ log (stirlingSeq n) + log 2 / 2 + 1 / n := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hy : 0 < y := by linarith
  have hg := interpolate_gamma n hn (y - 1/2 - n) (by linarith) (by linarith)
  rw [show (n : ℝ) + 1 + (y - 1/2 - n) = y + 1/2 by ring] at hg
  have hm := interpolate_main n y hn' (by linarith) (by linarith)
  have hs := log_stirlingSeq_formula n
  rw [log_mul (by norm_num) hn'.ne', log_div hn'.ne' (exp_pos _).ne', log_exp] at hs
  rw [weight, log_div (Gamma_pos_of_pos (by positivity)).ne' (exp_pos _).ne', log_exp]
  constructor <;> linarith [hg.1, hg.2, hm.1, hm.2]

/-- Stirling's formula for the gamma factor centered at `y + 1/2`. -/
theorem weight_limit_top : Tendsto weight atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let n (y : ℝ) := ⌊y - 1/2⌋₊
  have hn : Tendsto n atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1/2 : ℝ)) tendsto_id
  have hs : Tendsto (fun y => log (stirlingSeq (n y)) + log 2 / 2)
      atTop (𝓝 (log (Real.sqrt (2 * Real.pi)))) := by
    have h := ((tendsto_stirlingSeq_sqrt_pi.comp hn).log (by positivity)).add_const (log 2 / 2)
    rw [log_sqrt Real.pi_pos.le] at h
    rw [log_sqrt (by positivity), log_mul (by norm_num) Real.pi_pos.ne',
      add_div, add_comm]
    exact h
  have hb : ∀ᶠ y in atTop, log (stirlingSeq (n y)) + log 2 / 2 - 4 / n y ≤ log (weight y) ∧
      log (weight y) ≤ log (stirlingSeq (n y)) + log 2 / 2 + 1 / n y := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1 : ℝ)]
      with y hny hy
    exact log_weight_bounds (n y) hny y (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _)
  have ht : Tendsto (fun y => log (weight y)) atTop (𝓝 (log (Real.sqrt (2 * Real.pi)))) := by
    have hnr : Tendsto (fun y => (n y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have hl := hs.sub (hnr.const_div_atTop 4)
    have hu := hs.add (hnr.const_div_atTop 1)
    rw [sub_zero] at hl
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)
  have he := (Real.continuous_exp.tendsto _).comp ht
  rw [Real.exp_log (by positivity)] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact Real.exp_log (div_pos (Gamma_pos_of_pos (by positivity)) (exp_pos _))

end Sun524
