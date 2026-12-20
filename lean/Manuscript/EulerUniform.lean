import Manuscript.ComplexShift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv

/-! # Normal convergence with complex shifts

The coefficients are holomorphic on the disk of radius 1/6. On any closed
interval in (0,1), the same geometric estimates apply to every order of
Euler differentiation, uniformly up to the closed shift disk of radius 1/8.
-/

noncomputable section
open Complex Filter Topology
namespace Sun518.MS

/-- The shifted coefficient, with the initial value restored. -/
def bShift (z : ℂ) (n : ℕ) := exp (-z * Real.log 1728) * coeff z n

theorem bShift_real (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : bShift t n = (b t n : ℂ) := by
  induction n with
  | zero =>
    rw [bShift, coeff, mul_one, b_zero t ht, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 1728), ofReal_exp, ofReal_mul, ofReal_neg]
  | succ n ih =>
    have hn : b t (n+1) = A (n+t) * b t n / ((n:ℝ)+t+1)^3 := by
      rw [eq_div_iff (by positivity), mul_comm, b_recurrence t ht n]
    rw [hn, A, ofReal_div, ofReal_mul, ← ih, bShift, bShift, coeff]
    push_cast
    ring

theorem bShift_analytic (z : ℂ) (hz : ‖z‖ < 1/6) (n : ℕ) :
    AnalyticAt ℂ (fun y => bShift y n) z := by
  have ho : IsOpen {y : ℂ | ‖y‖ < 1/6} := isOpen_lt continuous_norm continuous_const
  refine DifferentiableOn.analyticAt ?_ (ho.mem_nhds hz)
  exact fun y hy => ((show DifferentiableAt ℂ (fun u => exp (-u * Real.log 1728)) y by
    fun_prop).mul (coeff_diff y hy n)).differentiableWithinAt

theorem bShift_succ (z : ℂ) (n : ℕ) :
    bShift z (n+1) = (((n:ℂ)+z+1/6)*((n:ℂ)+z+1/2)*((n:ℂ)+z+5/6)) /
      ((n:ℂ)+z+1)^3 * bShift z n := by
  rw [bShift, coeff, mul_left_comm, bShift]

theorem bShift_ratio (z : ℂ) (hz : ‖z‖ ≤ 1/8) (n : ℕ) :
    ‖bShift z (n+1) / bShift z n‖ ≤ 1 := by
  rw [norm_div, bShift, bShift, norm_mul, norm_mul]
  exact div_le_of_le_mul₀ (by positivity) zero_le_one
    ((mul_le_mul_of_nonneg_left (coeff_step_norm z (by linarith) n) (norm_nonneg _)).trans_eq
      (one_mul _).symm)

theorem bShift_norm_le (z : ℂ) (hz : ‖z‖ ≤ 1/8) (n : ℕ) : ‖bShift z n‖ ≤ 1728 := by
  rw [bShift, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (coeff_norm_le z (by linarith) n)).trans ?_
  rw [norm_exp, re_mul_ofReal, neg_re]
  exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg (by norm_num))
    (by linarith [(abs_le.mp (abs_re_le_norm z)).1]))).trans_eq (Real.exp_log (by norm_num))

/-- Euler differentiation in the positive real argument, at fixed complex shift. -/
def thetaC (f : ℝ → ℂ) (q : ℝ) := (q:ℂ) * deriv f q

def FcTerm (i n : ℕ) (z : ℂ) (q : ℝ) :=
  bShift z n * exp (((n:ℂ)+z) * Real.log q) * ((n:ℂ)+z)^i

private theorem term_formula (i n : ℕ) (z : ℂ) (q : ℝ) (hq : 0 < q) :
    FcTerm i n z q = exp (z * L q) * (coeff z n * (q:ℂ)^n) * ((n:ℂ)+z)^i := by
  rw [FcTerm, bShift, add_mul, exp_add, exp_nat_mul, ← ofReal_exp, Real.exp_log hq,
    L, Real.log_div hq.ne' (by norm_num), ofReal_sub, mul_sub, sub_eq_add_neg, exp_add]
  rw [neg_mul]
  ring

private theorem FcTerm_deriv (i n : ℕ) (z : ℂ) (q : ℝ) (hq : 0 < q) :
    HasDerivAt (FcTerm i n z) (FcTerm (i+1) n z q / (q:ℂ)) q := by
  refine (((((Real.hasDerivAt_log hq.ne').ofReal_comp.const_mul ((n:ℂ)+z)).cexp).const_mul
    (bShift z n)).mul_const (((n:ℂ)+z)^i)).congr_deriv ?_
  rw [FcTerm, pow_succ, ofReal_inv]
  ring

private def major (i : ℕ) (a b : ℝ) (n : ℕ) :=
  Real.exp (-L a) * b^n * ((n:ℝ)+1)^i

private theorem summable_major (i : ℕ) (a b : ℝ) (hb : 0 < b) (hb' : b < 1) :
    Summable (major i a b) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one i
    (r := b) (by rwa [Real.norm_of_nonneg hb.le])).mul_left (Real.exp (-L a)/b)
  refine ((summable_nat_add_iff 1).2 hs).congr fun n => ?_
  rw [major, Nat.cast_succ, pow_succ]
  field_simp

private theorem major_bound (i n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/6) (a b q : ℝ)
    (ha : 0 < a) (hb : b < 1) (hq : a ≤ q) (hq' : q ≤ b) :
    ‖FcTerm i n z q‖ ≤ major i a b n := by
  have hq₀ := ha.trans_le hq
  have hl : L a ≤ L q :=
    Real.log_le_log (by positivity) (by gcongr)
  have hl' : L q ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have he : ‖exp (z * L q)‖ ≤ Real.exp (-L a) := by
    rw [norm_exp, re_mul_ofReal, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonpos_right (show -1 ≤ z.re by
      linarith [(abs_le.mp (abs_re_le_norm z)).1]) hl']
  have hc : ‖coeff z n * (q:ℂ)^n‖ ≤ b^n := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq₀.le]
    exact (mul_le_of_le_one_left (by positivity) (coeff_norm_le z hz n)).trans
      (pow_le_pow_left₀ hq₀.le hq' _)
  rw [term_formula i n z q hq₀, major]
  exact norm_mul_le_of_le (norm_mul_le_of_le he hc)
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le_of_le (norm_natCast n).le (by linarith)) _))

private theorem series_deriv (i : ℕ) (z : ℂ) (hz : ‖z‖ < 1/6) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) :
    HasDerivAt (fun x => ∑' n, FcTerm i n z x)
      ((∑' n, FcTerm (i+1) n z q) / (q:ℂ)) q := by
  obtain ⟨a, ha, haq⟩ := exists_between hq
  obtain ⟨b, hqb, hb⟩ := exists_between hq'
  rw [← tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n => FcTerm i n z)
    (g' := fun n x => FcTerm (i+1) n z x / (x:ℂ)) (t := Set.Ioo a b)
    ((summable_major (i+1) a b (hq.trans hqb) hb).div_const a)
    isOpen_Ioo isPreconnected_Ioo (fun n x hx => FcTerm_deriv i n z x (ha.trans hx.1))
    ?_ ⟨haq, hqb⟩ (Summable.of_norm_bounded (summable_major i a b (hq.trans hqb) hb)
      (fun n => major_bound i n z hz a b q ha hb haq.le hqb.le)) ⟨haq, hqb⟩
  intro n x hx
  have hm := major_bound (i+1) n z hz a b x ha hb hx.1.le hx.2.le
  simpa only [norm_div, norm_real, Real.norm_of_nonneg (ha.trans hx.1).le] using
    div_le_div₀ ((norm_nonneg _).trans hm) hm ha hx.1.le

theorem Fc_euler_series (i : ℕ) (z : ℂ) (hz : ‖z‖ < 1/6) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) :
    thetaC^[i] (Fc z) q = ∑' n, FcTerm i n z q := by
  induction i generalizing q with
  | zero =>
    simp only [Function.iterate_zero_apply, Fc, T, term_formula 0 _ _ _ hq,
      pow_zero, mul_one, tsum_mul_left]
  | succ i ih =>
    rw [Function.iterate_succ_apply', thetaC]
    have he : thetaC^[i] (Fc z) =ᶠ[𝓝 q] (fun x => ∑' n, FcTerm i n z x) := by
      filter_upwards [lt_mem_nhds hq, gt_mem_nhds hq'] with x hx hx' using ih x hx hx'
    rw [he.deriv_eq, (series_deriv i z hz q hq hq').deriv,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hq.ne')]

theorem Fc_euler_uniform (i : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    TendstoUniformlyOn
      (fun N (x : ℂ × ℝ) => ∑ n ∈ Finset.range N, FcTerm i n x.1 x.2)
      (fun x => thetaC^[i] (Fc x.1) x.2) atTop
      {x | ‖x.1‖ ≤ 1/8 ∧ x.2 ∈ Set.Icc a b} := by
  refine (tendstoUniformlyOn_tsum_nat (f := fun n (x : ℂ × ℝ) => FcTerm i n x.1 x.2)
    (s := {x | ‖x.1‖ ≤ 1/8 ∧ x.2 ∈ Set.Icc a b})
    (summable_major i a b (ha.trans_le hab) hb) ?_).congr_right ?_
  · exact fun n x hx => major_bound i n x.1 (hx.1.trans_lt (by norm_num))
      a b x.2 ha hb hx.2.1 hx.2.2
  · exact fun x hx => (Fc_euler_series i x.1 (hx.1.trans_lt (by norm_num))
      x.2 (ha.trans_le hx.2.1) (hx.2.2.trans_lt hb)).symm

theorem Fc_euler_analytic (i : ℕ) (z : ℂ) (hz : ‖z‖ < 1/6) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) :
    AnalyticAt ℂ (fun y => thetaC^[i] (Fc y) q) z := by
  have ho : IsOpen {y : ℂ | ‖y‖ < 1/6} := isOpen_lt continuous_norm continuous_const
  have hd (n : ℕ) : DifferentiableOn ℂ (fun y => FcTerm i n y q) {y | ‖y‖ < 1/6} := by
    intro y hy
    exact (((bShift_analytic y hy n).differentiableAt.mul
      (show DifferentiableAt ℂ (fun x => exp (((n:ℂ)+x) * Real.log q)) y by fun_prop)).mul
      ((differentiableAt_id.const_add (n:ℂ)).pow i)).differentiableWithinAt
  have hs := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n y => FcTerm i n y q) (summable_major i q q hq hq') hd ho
    (fun n y hy => major_bound i n y hy q q q hq hq' le_rfl le_rfl)
  exact (hs.analyticAt (ho.mem_nhds hz)).congr
    (Eventually.mono (ho.mem_nhds hz) fun y hy =>
      (Fc_euler_series i y hy q hq hq').symm)

end Sun518.MS
