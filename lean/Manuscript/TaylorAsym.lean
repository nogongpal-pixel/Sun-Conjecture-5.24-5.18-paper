import Manuscript.CoeffControl
import Manuscript.Quad

/-! # Endpoint normalization of the Taylor coefficients in Section 6

Separate the elementary exponential from the shifted power series. The
Cauchy bound for the series minus its constant term is proportional to
`q`, so the first three coefficients of that tail remain of order `q`.
-/

noncomputable section
open Filter Topology Set Asymptotics Real
namespace Sun518.MS

private abbrev atZeroRight := 𝓝[>] (0:ℝ)

private theorem mul_cubic (f g : ℝ → ℝ) (hf : f =O[atZeroRight] (fun t => t^3))
    (hg : ContinuousAt g 0) : (fun t => f t * g t) =O[atZeroRight] (fun t => t^3) := by
  have h := (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).isBigO_one ℝ
  exact (hf.mul h).congr_right fun _ => mul_one _

private theorem exp_times_tail (g : ℝ → ℝ) (a b c l : ℝ)
    (hg : (fun t => g t - (a+t*b+t^2*c)) =O[atZeroRight] (fun t => t^3)) :
    (fun t => exp (t*l) * (1+g t) -
      (1+a + t*(l*(1+a)+b) + t^2*(l^2/2*(1+a)+l*b+c)))
      =O[atZeroRight] (fun t => t^3) := by
  have h₀ := mul_cubic _ (fun t => exp (t*l)) hg (by fun_prop)
  have h₁ := mul_cubic _ (fun t => 1+a+t*b+t^2*c) (exp_quad l) (by fun_prop)
  have h₂ := mul_cubic (fun t => t^3) (fun t => l*c+l^2/2*(b+t*c))
    (isBigO_refl _ _) (by fun_prop)
  exact ((h₀.add h₁).add h₂).congr_left fun t => by ring

private def tailSeries (q : ℝ) (z : ℂ) := T z q - 1
private def tailCoeff (j : ℕ) (q : ℝ) := realCoeff (tailSeries q) (1/10) j

private theorem tail_diff (q : ℝ) (hq : 0 < q) (hq' : q < 1) (z : ℂ) (hz : ‖z‖ < 1/8) :
    DifferentiableAt ℂ (tailSeries q) z := by
  have hd : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (y * L q)) z := by fun_prop
  have he : tailSeries q = fun y => Fc y q / Complex.exp (y * L q) - 1 := by
    funext y
    rw [tailSeries, Fc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [he]
  exact ((Fc_diff z hz q hq hq').div hd (Complex.exp_ne_zero _)).sub_const _

private theorem fc_shift_bound (q : ℝ) (hq : 0 < q) (hq' : q ≤ u)
    (z : ℂ) (hz : ‖z‖ < 1/8) :
    ‖Fc z q‖ ≤ exp |L q| * (2*q+1) := by
  rw [Fc, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  apply mul_le_mul _ _ (norm_nonneg _) (exp_pos _).le
  · apply exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_re_le_norm z).trans
        (hz.le.trans (by norm_num))))
  · simpa only [sub_add_cancel, norm_one] using
      (norm_add_le (T z q - 1) 1).trans (add_le_add_right (T_bound z hz q hq hq') _)

private theorem tailCoeff_small (j : ℕ) :
    tailCoeff j =O[atZeroRight] (fun q => q) := by
  apply IsBigO.of_bound (2*10^j)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < u by norm_num [u])] with q hq
  have h₁ := hq.2.trans (by norm_num [u] : u < 1)
  have hh := realCoeff_bound (tailSeries q) (2*q) (tail_diff q hq.1 h₁)
    (fun z hz => T_bound z hz q hq.1 hq.2.le) j
  rw [norm_eq_abs, norm_of_nonneg hq.1.le]
  exact hh.trans_eq (by ring)

private theorem coeff_product (q : ℝ) (hq : 0 < q) (hq' : q ≤ u) :
    tc 0 0 q = 1+tailCoeff 0 q ∧
    tc 1 0 q = L q*(1+tailCoeff 0 q)+tailCoeff 1 q ∧
    tc 2 0 q = L q^2/2*(1+tailCoeff 0 q)+L q*tailCoeff 1 q+tailCoeff 2 q := by
  have h₁ := hq'.trans_lt (by norm_num [u] : u < 1)
  have hf := realCoeff_expansion (fun z => Fc z q) (exp |L q| * (2*q+1))
    (by positivity) (fun z hz => Fc_diff z hz q hq h₁) (fc_shift_bound q hq hq')
  have hg := realCoeff_expansion (tailSeries q) (2*q) (by positivity) (tail_diff q hq h₁)
    (fun z hz => T_bound z hz q hq hq')
  have he := exp_times_tail (fun t => (tailSeries q t).re) (tailCoeff 0 q)
    (tailCoeff 1 q) (tailCoeff 2 q) (L q) hg
  refine match_quad _ _ _ _ _ _ (fun t => (Fc t q).re) hf (he.congr_left fun t => ?_)
  simp only [Fc, tailSeries, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]
  ring

private def logSquare (q : ℝ) := 1+|L q|^2

private theorem coeff_log_bounds :
    (fun _ => (1:ℝ)) =O[atZeroRight] logSquare ∧
    L =O[atZeroRight] logSquare ∧
    (fun q => L q^2) =O[atZeroRight] logSquare := by
  refine ⟨IsBigO.of_bound' ?_, IsBigO.of_bound' ?_, IsBigO.of_bound' ?_⟩
  all_goals
    filter_upwards with q
    unfold logSquare
    rw [norm_eq_abs, norm_of_nonneg (by positivity)]
  · rw [abs_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · nlinarith [sq_nonneg (1-|L q|)]
  · rw [abs_pow]
    exact le_add_of_nonneg_left zero_le_one

/-- Endpoint behavior of the three Taylor coefficients before identifying
them with the normalized homogeneous solutions. -/
theorem tc_asym (j : ℕ) (hj : j ≤ 2) :
    (fun q => tc j 0 q - L q ^ j / j.factorial) =O[𝓝[>] (0:ℝ)]
      (fun q => q*(1+|L q|^2)) := by
  obtain ⟨h₀,h₁,h₂⟩ := coeff_log_bounds
  have he : ∀ᶠ q in atZeroRight, q ∈ Ioo 0 u := Ioo_mem_nhdsGT (show 0 < u by norm_num [u])
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · refine ((tailCoeff_small 0).mul h₀).congr' (he.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    simp [(coeff_product q hq.1 hq.2.le).1]
  · have hh := ((tailCoeff_small 0).mul h₁).add ((tailCoeff_small 1).mul h₀)
    refine hh.congr' (he.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
    norm_num [(coeff_product q hq.1 hq.2.le).2.1]
    ring
  · have hh := ((((tailCoeff_small 0).mul h₂).const_mul_left (1/2:ℝ)).add
      ((tailCoeff_small 1).mul h₁)).add ((tailCoeff_small 2).mul h₀)
    refine hh.congr' (he.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
    norm_num [(coeff_product q hq.1 hq.2.le).2.2, Nat.factorial]
    ring

end Sun518.MS
