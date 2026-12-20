import Manuscript.CoeffDefs

/-! # A common Cauchy bound for the first three Taylor coefficients -/
noncomputable section
open Filter Topology Set Asymptotics Real
namespace Sun518.MS

theorem realCoeff_bound (f : ℂ → ℂ) (K : ℝ)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K) (j : ℕ) :
    |realCoeff f (1/10) j| ≤ K*10^j := by
  have ha := (cauchyPowerSeries f 0 (1/10) j).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one, Finset.prod_const_one, mul_one] at ha
  exact (Complex.abs_re_le_norm _).trans (ha.trans (by
    simpa only [one_div, inv_inv] using coeff_norm f (1/10) K (by norm_num) (by norm_num) hd hb j))

theorem realCoeff_bound3 (f : ℂ → ℂ) (K : ℝ) (hK : 0 < K)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K) (t : ℝ) (ht : 0 < t) (ht' : t < 1/16) :
    |(f t).re - (realCoeff f (1/10) 0 + t*realCoeff f (1/10) 1 + t^2*realCoeff f (1/10) 2)|
      ≤ (3000*K)*t^3 := by
  refine (taylor_bound f (1/10) K (by norm_num) (by norm_num) hd hb t ht (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-t/(1/10))]
  linarith [mul_lt_mul_of_pos_left ht' (by positivity : 0 < 30000*K*t^3),show 0 < K*t^3 by positivity]

theorem realCoeff_expansion (f : ℂ → ℂ) (K : ℝ) (hK : 0 < K)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K) :
    (fun t : ℝ => (f t).re - (realCoeff f (1/10) 0 + t*realCoeff f (1/10) 1 +
      t^2*realCoeff f (1/10) 2)) =O[𝓝[>] (0:ℝ)] (fun t => t^3) :=
  IsBigO.of_bound (3000*K) (Eventually.mono
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/16 by norm_num)) (fun t ht =>
      by simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 3)] using
        realCoeff_bound3 f K hK hd hb t ht.1 ht.2))
end Sun518.MS
