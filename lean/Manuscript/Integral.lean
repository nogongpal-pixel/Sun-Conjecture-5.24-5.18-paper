import Sun518.Triangle
import Sun518.Coeff
import Sun518.TopEdge
import Sun518.Bound

/-! # Endpoint moments and integrability for the triangular identity

At the symmetric endpoint the finite triangle gives half a quadratic form
in three truncated moments. The same geometric bounds apply to the series
on the decreasing branch of the parameter curve.
-/

noncomputable section
open Filter Topology Finset
open MeasureTheory (volume)
namespace Sun518.MS

private theorem B_geom (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ‖B (n+t)‖ ≤ rho^n * ‖B t‖ := by
  rw [← Complex.norm_real, ← Bc_real, ← Complex.norm_real (B t), ← Bc_real,
    Complex.ofReal_add, Complex.ofReal_natCast]
  induction n with
  | succ n ih =>
    have hz : -(1/6:ℝ) < ((n:ℂ) + t).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, add_right_comm, Bc_shift _ hz, pow_succ', mul_assoc]
    exact norm_mul_le_of_le (ratio_bound _ hz) ih
  | zero => simp

/-- The shifted series converges at every nonnegative real shift. -/
theorem summable_g_nonneg (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n : ℕ => g (n+t)) := by
  have hs (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (r := rho) (by norm_num [rho])
  have hm := ((((hs 2).mul_left 532).add ((hs 1).mul_left (1064*t+126))).add
    ((hs 0).mul_left (P t))).mul_right ‖B t‖
  refine Summable.of_norm_bounded hm fun n =>
    (norm_mul_le_of_le le_rfl (B_geom t ht n)).trans_eq ?_
  rw [P, Real.norm_of_nonneg (by positivity), P]
  ring

private def momN (t : ℝ) (N j : ℕ) : ℝ :=
  ∑ n ∈ range N, w t u n * ((n:ℝ)+t)^j

private theorem tri_mom (t : ℝ) (N : ℕ) :
    tri t 64 N = 1/2 * edgeForm (momN t N) (momN t N) := by
  rw [tri_64]
  apply congrArg ((1/2 : ℝ) * ·)
  simp only [edgeForm, mul_assoc (3:ℝ), momN, sum_mul]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [R64]
  ring

private theorem tendsto_momN (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (momN t) atTop (𝓝 (mom t)) :=
  tendsto_pi_nhds.mpr fun j => (summable_mom t ht j).hasSum.tendsto_sum_nat

theorem tri_start (t : ℝ) (ht : 0 < t) :
    Tendsto (tri t 64) atTop (𝓝 (edge t t / 2)) := by
  have hc : Continuous (fun x : ℕ → ℝ => 1/2 * edgeForm x x) := by
    unfold edgeForm
    fun_prop
  rw [funext (tri_mom t), div_eq_inv_mul (edge t t) 2]
  simpa only [one_div, Function.comp_def, edge] using
    (hc.tendsto (mom t)).comp (tendsto_momN t ht.le)

private theorem w_geo (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 ≤ h) (n : ℕ) :
    ‖w t (r h) n‖ ≤ u^n := by
  rw [Real.norm_of_nonneg (weight_pos ht.le (r_pos h hh) n).le]
  exact (weight_le_pow ht.le (r_pos h hh)
    ((r_le_u h hh).trans (by norm_num [u])) n).trans
    (pow_le_pow_left₀ (r_pos h hh).le (r_le_u h hh) _)

private theorem u_geom : Summable (fun n : ℕ => u^n) :=
  summable_geometric_of_lt_one (by norm_num [u]) (by norm_num [u])

private def factor (t h : ℝ) := Real.exp (t * L (p h)) * lp h * M h

private theorem factor_cont (t h : ℝ) (hh : 64 ≤ h) : ContinuousAt (factor t) h :=
  (((continuousAt_const.mul (((p_deriv h hh).continuousAt.div_const 1728).log
    (div_ne_zero (p_pos h hh).ne' (by norm_num)))).rexp).mul (lp_cont h hh)).mul
    (M_deriv h hh).continuousAt

private def fullI (t h : ℝ) := factor t h * F t (r h)

theorem continuousOn_F_r (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun h => F t (r h)) (Set.Ici 64) :=
  continuousOn_tsum (f := fun n h => w t (r h) n)
    (fun n h hh => (weight_continuousAt (r_pos h hh) (r_deriv h hh).continuousAt t n).continuousWithinAt)
    u_geom (fun n h hh => w_geo t ht h hh n)

theorem intervalIntegrable_F_r (t a b : ℝ) (ht : 0 < t) (ha : 64 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable
      (fun h => Real.exp (t*L (p h)) * lp h * M h * F t (r h)) volume a b := by
  have hc : ContinuousOn (fullI t) (Set.Ici 64) :=
    ContinuousOn.mul (fun h hh => (factor_cont t h hh).continuousWithinAt) (continuousOn_F_r t ht)
  refine (hc.mono (show Set.uIcc a b ⊆ Set.Ici 64 from ?_)).intervalIntegrable
  exact fun _ hh => ha.trans ((Set.uIcc_of_le hb ▸ hh : _ ∈ Set.Icc a b).1)

end Sun518.MS
