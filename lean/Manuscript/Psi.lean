import Manuscript.Small
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv

/-! # The constant in the zero-balanced Gauss continuation

Convexity of `log Γ` and the functional equation give the asymptotic
`ψ(x) - log x → 0`. The residuals in the duplication and triplication
formulas are periodic, hence equal to their limits at infinity. Together
they determine the constant at the two complementary sixths.
-/

noncomputable section
namespace Sun518.MS
open Set Real Filter Topology Asymptotics

def psi (x : ℝ) : ℝ := deriv Gamma x / Gamma x

theorem psi_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt (log ∘ Gamma) (psi x) x := by
  have hd := differentiableAt_Gamma (s := x) fun n hn => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hd.hasDerivAt.log (Gamma_pos_of_pos hx).ne'

private theorem logGamma_step (x : ℝ) (hx : 0 < x) :
    (log ∘ Gamma) (x+1) = log x + (log ∘ Gamma) x := by
  simp only [Function.comp_apply, Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']

theorem psi_step (x : ℝ) (hx : 0 < x) : psi (x+1) = 1/x + psi x := by
  have hf := (psi_deriv (x+1) (by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
  have hg := ((hasDerivAt_id' x).log hx.ne').add (psi_deriv x hx)
  rw [mul_one] at hf
  exact hf.unique (hg.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono logGamma_step))

theorem psi_limit : Tendsto (fun x => psi x - log x) atTop (𝓝 0) := by
  have lb := (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  rw [neg_zero] at lb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lb tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hp : 0 < x+1 := by positivity
    have he := convexOn_log_Gamma.slope_le_of_hasDerivAt hx hp
      (by linarith) (psi_deriv (x+1) hp)
    rw [slope_def_field, logGamma_step x hx, psi_step x hx, one_div] at he
    simp only [add_sub_cancel_left, add_sub_cancel_right, div_one] at he
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hp : 0 < x+1 := by positivity
    have he := convexOn_log_Gamma.le_slope_of_hasDerivAt hx hp
      (by linarith) (psi_deriv x hx)
    rw [slope_def_field, logGamma_step x hx] at he
    simp only [add_sub_cancel_left, add_sub_cancel_right, div_one] at he
    linarith

private theorem psi_scaled (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    Tendsto (fun x => psi ((x+c)/a) - log x) atTop (𝓝 (-log a)) := by
  have hl : Tendsto (fun x : ℝ => (x+c)/a) atTop atTop :=
    (tendsto_atTop_add_const_right atTop c tendsto_id).atTop_div_const ha
  have hh : Tendsto (fun x : ℝ => 1+c/x) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop c).const_add 1
  have ht := ((psi_limit.comp hl).add (hh.log one_ne_zero)).sub_const (log a)
  rw [log_one, add_zero, zero_sub] at ht
  refine ht.congr' ((eventually_gt_atTop 0).mono ?_)
  intro x hx
  dsimp only [Function.comp_apply]
  rw [show 1+c/x = (x+c)/x by field_simp,
    log_div (by positivity) ha.ne', log_div (by positivity) hx.ne']
  ring

private theorem const_of_periodic_limit (f : ℝ → ℝ) (v : ℝ)
    (hper : ∀ x : ℝ, 0 < x → f (x+1) = f x)
    (hl : Tendsto f atTop (𝓝 v)) (x : ℝ) (hx : 0 < x) : f x = v := by
  have he (n : ℕ) : f ((n:ℝ)+x) = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_right_comm, hper _ (by positivity), ih]
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+x) atTop atTop :=
    tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (he n).symm)) (hl.comp hn)

theorem psi_double (x : ℝ) (hx : 0 < x) :
    psi (x/2) + psi ((x+1)/2) - 2*psi x = -2*log 2 := by
  refine const_of_periodic_limit (fun y => psi (y/2) + psi ((y+1)/2) - 2*psi y)
    _ ?_ ?_ x hx
  · intro y hy
    dsimp only
    rw [show (y+1+1)/2 = y/2 + 1 by ring, psi_step _ (by positivity), psi_step y hy, div_div_eq_mul_div]
    ring
  · have hh := ((psi_scaled 2 0 (by norm_num) le_rfl).add
      (psi_scaled 2 1 (by norm_num) zero_le_one)).sub (psi_limit.const_mul 2)
    rw [show -log 2 + -log 2 - 2*0 = -2*log 2 by ring] at hh
    exact hh.congr (fun _ => by simp only [add_zero]; ring)

theorem psi_triple (x : ℝ) (hx : 0 < x) :
    psi (x/3) + psi ((x+1)/3) + psi ((x+2)/3) - 3*psi x = -3*log 3 := by
  refine const_of_periodic_limit (fun y => psi (y/3) + psi ((y+1)/3) + psi ((y+2)/3) - 3*psi y)
    _ ?_ ?_ x hx
  · intro y hy
    dsimp only
    rw [show y+1+1 = y+2 by ring, show (y+1+2)/3 = y/3 + 1 by ring,
      psi_step _ (by positivity), psi_step y hy, div_div_eq_mul_div]
    ring
  · have hh := (((psi_scaled 3 0 (by norm_num) le_rfl).add
      (psi_scaled 3 1 (by norm_num) zero_le_one)).add
      (psi_scaled 3 2 (by norm_num) (by norm_num))).sub (psi_limit.const_mul 3)
    rw [show -log 3 + -log 3 + -log 3 - 3*0 = -3*log 3 by ring] at hh
    exact hh.congr (fun _ => by simp only [add_zero]; ring)

theorem psi_sixths : 2*psi 1 - psi (1/6) - psi (5/6) = log 432 := by
  have hd := psi_double (1/3) (by norm_num)
  have he := psi_double (2/3) (by norm_num)
  have ht := psi_triple 1 one_pos
  norm_num at hd he ht
  rw [show (432:ℝ) = 2^4*3^3 by norm_num, log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  push_cast
  linarith

end Sun518.MS
