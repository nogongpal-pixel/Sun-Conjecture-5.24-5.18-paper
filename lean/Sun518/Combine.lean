import Sun518.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.ZetaValues

/-! # Gamma quotient and extraction of the five Taylor coefficients

Euler's limit formula in logarithmic form cancels the constant and linear
terms before passing to the limit. The error from the three logarithms is
bounded by a multiple of the convergent fourth-power sum.
-/

noncomputable section
open Real Filter Asymptotics Finset
open scoped Topology

namespace Sun518

/-- The asymptotic identity obtained from the two bilinear forms. -/
def Reduction : Prop :=
  (fun t => S t/375 -
      (J t^2 * (-(1/(4*π^2)) + 11/3*t^2 - 4*π^2*t^4) +
       J t/(2*π^2)*(1-8*π^2*t^2))) =O[𝓝[>] (0:ℝ)] (fun t => t^6)

private def logTerm (x : ℝ) : ℝ :=
  -log (1+6*x) + log (1+3*x) + 3*log (1+x)

private theorem logTerm_div (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    logTerm (t / ↑(k+1)) =
      -log (6*t+1+k) - 3*log (1+k) + log (3*t+1+k) + 3*log (t+1+k) := by
  have h (x : ℝ) (hx : 0 ≤ x) :
      log (1+x/((k:ℝ)+1)) = log (x+1+k) - log (1+k) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  unfold logTerm
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc,
    h _ (by positivity), h _ (by positivity), h _ ht]
  ring

open Real.BohrMollerup in
private theorem tendsto_logJ (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+2), logTerm (t/k))
      atTop (𝓝 (log (J t))) := by
  have h₆ := tendsto_log_gamma (show 0 < 6*t+1 by positivity)
  have h₃ := tendsto_log_gamma (show 0 < 3*t+1 by positivity)
  have h₁ := tendsto_log_gamma (show 0 < t+1 by positivity)
  have h₀ := tendsto_log_gamma (show (0:ℝ) < 1 by norm_num)
  have h := ((h₆.add (h₀.const_mul 3)).sub h₃).sub (h₁.const_mul 3)
  rw [J, log_div (Gamma_pos_of_pos (by positivity)).ne'
    (mul_pos (Gamma_pos_of_pos (by positivity))
      (pow_pos (Gamma_pos_of_pos (by positivity)) _)).ne',
    log_mul (Gamma_pos_of_pos (by positivity)).ne'
      (pow_pos (Gamma_pos_of_pos (by positivity)) _).ne',
    log_pow, Nat.cast_ofNat, ← sub_sub]
  rw [Gamma_one, log_one, mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [show n + 2 = n + 1 + 1 by rfl, sum_range_succ']
  simp only [logGammaSeq, logTerm_div t ht, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    ← mul_sum, Nat.cast_zero, div_zero, show logTerm 0 = 0 by simp [logTerm]]
  ring

private theorem log_remainder (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |log (1+x) - (x - x^2/2 + x^3/3)| ≤ 2*x^4 := by
  have h := abs_log_sub_add_sum_range_le
    (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; linarith) 3
  rw [abs_neg, abs_of_nonneg hx] at h
  norm_num [sum_range_succ] at h
  refine le_trans (b := x^4 / (1-x)) ?_ ?_
  · convert h using 2
    ring
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (pow_nonneg hx 4)]

private theorem logTerm_remainder (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/12) :
    |logTerm x - (12*x^2 - 62*x^3)| ≤ 2760*x^4 := by
  have h₆ := abs_le.mp (log_remainder (6*x) (by positivity) (by linarith))
  have h₃ := abs_le.mp (log_remainder (3*x) (by positivity) (by linarith))
  have h₁ := abs_le.mp (log_remainder x hx (by linarith))
  unfold logTerm
  rw [abs_le]
  constructor <;> linarith

private theorem hasSum_cube :
    HasSum (fun k : ℕ => 1 / (k:ℝ)^3) zeta3 := by
  have hs := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  have h := hs.hasSum
  rw [hs.tsum_eq_zero_add] at h
  simpa [zeta3] using h

private theorem logJ_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/12) :
    |log (J t) - (2*π^2*t^2 - 62*zeta3*t^3)| ≤ 2760*t^4*(π^4/90) := by
  have h₂ := (hasSum_zeta_two.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul (12*t^2)
  have h₃ := (hasSum_cube.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul (62*t^3)
  have h₄ := (hasSum_zeta_four.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul (2760*t^4)
  rw [show 2*π^2*t^2 - 62*zeta3*t^3 = 12*t^2*(π^2/6) - 62*t^3*zeta3 by ring]
  refine le_of_tendsto_of_tendsto ((tendsto_logJ t ht).sub (h₂.sub h₃)).abs h₄ ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have hx : t / (k:ℝ) ≤ 1/12 := by
    rcases k with _ | k
    · norm_num
    · exact (div_le_self ht (by simp)).trans ht'
  convert logTerm_remainder (t/k) (by positivity) hx using 1 <;> simp only [div_pow] <;> ring_nf

theorem logJ_expansion :
    (fun t => log (J t) - (2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝[>] (0:ℝ)] (fun t => t^4) := by
  apply IsBigO.of_bound (2760 * (π^4 / 90))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/12))] with t ht ht'
  change 0 < t at ht
  rw [norm_eq_abs, norm_of_nonneg (pow_nonneg ht.le _), mul_right_comm (2760:ℝ)]
  exact logJ_bound t ht.le ht'

private theorem continuous_times_error {f g : ℝ → ℝ} {n : ℕ}
    (hf : ContinuousAt f 0) (hg : g =O[𝓝[>] (0:ℝ)] (fun t => t^n)) :
    (fun t => f t * g t) =O[𝓝[>] (0:ℝ)] (fun t => t^n) := by
  simpa only [one_mul] using
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).mul hg

private theorem quadratic_bound {f : ℝ → ℝ}
    (hf : (fun t => f t - (2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝[>] (0:ℝ)] (fun t => t^4)) :
    f =O[𝓝[>] (0:ℝ)] (fun t => t^2) := by
  have h₂ := isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)
  have h₄ := (continuous_times_error (f := fun t => t^2) (by fun_prop) h₂).congr_left
    (f₂ := fun t => t^4) (fun t => by ring)
  have hp := continuous_times_error (f := fun t => 2*π^2 - 62*zeta3*t) (by fun_prop) h₂
  exact ((hf.trans h₄).add hp).congr_left fun t => by ring

/-- The expansion of the Gamma quotient needed in the last algebraic step. -/
theorem J_expansion :
    (fun t => J t - (1 + 2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝[>] (0:ℝ)] (fun t => t^4) := by
  have hlog := quadratic_bound (f := fun t => log (J t)) logJ_expansion
  have hl : Tendsto (fun t => log (J t)) (𝓝[>] 0) (𝓝 0) :=
    hlog.trans_tendsto (by
      simpa using ((continuous_id'.pow 2 : Continuous (fun t : ℝ => t^2)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hexp : (fun t => J t - 1 - log (J t)) =O[𝓝[>] (0:ℝ)]
      (fun t => log (J t)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin, hl.abs.eventually
      (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with t ht ht'
    change 0 < t at ht
    have hj : 0 < J t := div_pos (Gamma_pos_of_pos (by positivity))
      (mul_pos (Gamma_pos_of_pos (by positivity)) (pow_pos (Gamma_pos_of_pos (by positivity)) _))
    rw [one_mul, norm_eq_abs, norm_of_nonneg (sq_nonneg _)]
    simpa only [exp_log hj] using abs_exp_sub_one_sub_id_le (x := log (J t)) ht'
  have hs := (hlog.pow 2).congr_right (g₂ := fun t => t^4) (fun t => by ring)
  exact ((hexp.trans hs).add logJ_expansion).congr_left fun t => by ring

/-- The error in the cubic approximation of `J` is multiplied by a factor
of order two. Thus fourth- and fifth-order terms of `J` are unnecessary. -/
theorem expansion_of_reduction (h : Reduction) : Expansion := by
  unfold Reduction at h
  let δ (t : ℝ) := J t - 1
  let c (t : ℝ) := 2*π^2 - 62*zeta3*t
  have hd : δ =O[𝓝[>] (0:ℝ)] (fun t => t^2) :=
    quadratic_bound (J_expansion.congr_left fun t => by dsimp [δ]; ring)
  have h₂ := isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)
  have h₆ := isBigO_refl (fun t : ℝ => t^6) (𝓝[>] 0)
  have hlin := continuous_times_error
    (f := fun t => 10/3 - 8*π^2*t^2 - c t/(4*π^2)) (by unfold c; fun_prop) h₂
  have herror := ((hlin.sub (hd.const_mul_left (1/(4*π^2)))).mul J_expansion).congr_right
    (g₂ := fun t => t^6) (fun t => by ring)
  have hsq := continuous_times_error
    (f := fun t => 11/3 - 4*π^2*t^2) (by fun_prop)
    ((h₂.mul (hd.pow 2)).congr_right (g₂ := fun t => t^6) (fun t => by ring))
  have hpoly := continuous_times_error
    (f := fun t => -8*π^2*c t - 62^2*zeta3^2/(4*π^2)) (by unfold c; fun_prop) h₆
  unfold Expansion
  refine ((((h.add herror).add hsq).add hpoly).const_mul_left 375).congr_left fun t => ?_
  dsimp [mainPoly, δ, c]
  field_simp [pi_ne_zero]
  ring

end Sun518
