import Sun518.Analytic

/-! # Sun's harmonic-number identity

The logarithmic derivative of Gamma at consecutive positive integers
differs by a reciprocal. The common derivative at 1 cancels between
the numerator and denominator of the shifted gamma quotient. -/

noncomputable section
open Filter Topology Real
namespace Sun518

def harmonicR (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)

private theorem gamma_nat_deriv (n : ℕ) :
    HasDerivAt Gamma ((harmonicR n + deriv Gamma 1) * Gamma ((n:ℝ)+1)) ((n:ℝ)+1) := by
  induction n with
  | zero =>
    simp only [harmonicR, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
      Gamma_one, mul_one]
    exact (differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  | succ n ih =>
    rw [Nat.cast_succ]
    have d := (hasDerivAt_id' ((n:ℝ)+1+1)).sub_const 1
    have h := d.fun_mul (ih.comp_of_eq _ d (by simp))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_gt_nhds (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < (n:ℝ)+1+1)] with x hx
      simpa only [sub_add_cancel, Function.comp_apply] using
        Gamma_add_one (ne_of_gt (sub_pos.mpr hx))
    · simp only [Function.comp_apply, add_sub_cancel_right, harmonicR, Finset.sum_range_succ]
      rw [Gamma_add_one (by positivity : (n:ℝ)+1 ≠ 0)]
      field_simp
      ring

private theorem B_nat_deriv (n : ℕ) :
    HasDerivAt B (6 * B n * (harmonicR (6*n) - harmonicR n - log 10)) (n:ℝ) := by
  have d := hasDerivAt_id' (n:ℝ)
  have hn := (gamma_nat_deriv (6*n)).comp_of_eq _ ((d.const_mul 6).add_const 1)
    (by push_cast; rfl)
  have hd := (gamma_nat_deriv n).comp_of_eq _ (d.add_const 1) rfl
  have he := ((d.const_mul 6).const_mul (log 10)).exp
  have hp : 0 < Gamma ((n:ℝ)+1) := Gamma_pos_of_pos (by positivity)
  unfold B
  simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 10)]
  refine (hn.fun_div (he.fun_mul (hd.fun_pow 6)) ?_).congr_deriv ?_
  · simp only [Function.comp_apply]
    positivity
  · simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring

private theorem g_nat_deriv (n : ℕ) :
    deriv g n = 2 * B n * (3*P n*(harmonicR (6*n)-harmonicR n) + 532*n + 63) -
      6 * log 10 * g n := by
  have d := hasDerivAt_id' (n:ℝ)
  have hP := (((d.fun_pow 2).const_mul 532).fun_add (d.const_mul 126)).add_const 9
  rw [g, P]
  convert (hP.fun_mul (B_nat_deriv n)).deriv using 1
  ring

private theorem S_at_zero (he : Expansion) : S 0 = 375/(4*π^2) := by
  have hpoly : ContinuousAt mainPoly 0 := by unfold mainPoly; fun_prop
  have h := (smooth_S.continuousAt.sub hpoly).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hzero := he.trans_tendsto (by simpa using hx.pow 6)
  have heq := tendsto_nhds_unique h hzero
  simpa [mainPoly, sub_eq_zero] using heq

private theorem B_at_nat (n : ℕ) :
    B n = ((6*n).factorial:ℝ) / (10^(6*n) * (n.factorial:ℝ)^6) := by
  rw [B, show 6*(n:ℝ) = ((6*n:ℕ):ℝ) by push_cast; rfl,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, rpow_natCast]

/-- Sun's harmonic identity, Conjecture 60(i), including convergence. -/
theorem harmonic_identity_of_expansion (he : Expansion) :
    HasSum (fun n : ℕ => ((6*n).factorial:ℝ) / (10^(6*n) * (n.factorial:ℝ)^6) *
      (3*P n*(harmonicR (6*n)-harmonicR n) + 532*n + 63)) (1125*Real.log 10/(4*Real.pi^2)) := by
  have h₀ := sum_derivatives 0
  simp only [iteratedDeriv_zero, S_at_zero he] at h₀
  have h₁ := (of_expansion he).1
  simp only [iteratedDeriv_one] at h₁
  have h := (h₁.add (h₀.mul_left (6*log 10))).mul_left (1/2:ℝ)
  rw [show (1/2:ℝ) * (0 + 6*log 10 * (375/(4*π^2))) = 1125*log 10/(4*π^2) by ring] at h
  refine h.congr_fun fun n => ?_
  rw [g_nat_deriv, B_at_nat]
  ring

end Sun518
