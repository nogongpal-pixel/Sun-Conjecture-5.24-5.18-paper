import Sun524.JBound
import Sun524.Shifts
import Sun524.Termwise
import Mathlib.Analysis.PSeries

/-! # The initial row is twice differentiable

Extending the successive-term recurrence to a small complex disc gives
a summable majorant and justifies differentiation on the real axis.
-/

noncomputable section
namespace Sun524
open Filter

private def Wc (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => uc z k * Wc z k

private def jTerm (k : ℕ) (z : ℂ) := (2*(k:ℂ)+z) * Wc z k

private def jSum (z : ℂ) := ∑' k, jTerm k z

private def jDisc : Set ℂ := {z | ‖z‖ < 1/1000}

private theorem jDisc_open : IsOpen jDisc := isOpen_lt continuous_norm continuous_const

private theorem jDisc_zero : (0:ℂ) ∈ jDisc := by norm_num [jDisc]

private theorem Wc_bound (k : ℕ) (z : ℂ) (hz : z ∈ jDisc) :
    ‖Wc z (k+1)‖ ≤ 100 / ((k:ℝ)+1)^3 := by
  induction k with
  | zero => simpa [Wc] using uc_zero_bound z hz
  | succ k ih =>
      rw [Wc, norm_mul]
      refine (mul_le_mul (uc_bound _ (by omega) z hz) ih (norm_nonneg _) (by positivity)).trans_eq ?_
      push_cast
      field_simp

private def jMajorant : ℕ → ℝ
  | 0 => 1
  | k+1 => 300 / ((k:ℝ)+1)^2

private theorem jTerm_bound (k : ℕ) (z : ℂ) (hz : z ∈ jDisc) :
    ‖jTerm k z‖ ≤ jMajorant k := by
  cases k with
  | zero => simpa [jTerm, jMajorant, Wc] using
      (show ‖z‖ ≤ 1 from (show ‖z‖ < 1/1000 from hz).le.trans (by norm_num))
  | succ k =>
      have h : ‖2*((k+1:ℕ):ℂ)+z‖ ≤ 3*((k:ℝ)+1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, Nat.cast_succ]
        linarith [show ‖z‖ < 1/1000 from hz, Nat.cast_nonneg (α := ℝ) k]
      rw [jTerm, norm_mul, jMajorant]
      refine (mul_le_mul h (Wc_bound k z hz) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
      norm_num

private theorem jUniform : TendstoLocallyUniformlyOn
    (fun s : Finset ℕ => fun z => ∑ k ∈ s, jTerm k z) jSum atTop jDisc := by
  have hs : Summable jMajorant := by
    apply (summable_nat_add_iff 1).mp
    simpa [jMajorant, mul_div_assoc'] using
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 300
  exact (tendstoUniformlyOn_tsum (f := jTerm) (s := jDisc)
    hs jTerm_bound).tendstoLocallyUniformlyOn

private theorem uc_diff (k : ℕ) (z : ℂ) (hz : z ∈ jDisc) :
    DifferentiableAt ℂ (fun w => uc w k) z := by
  have hr : -(1/1000:ℝ) < z.re := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1, show ‖z‖ < 1/1000 from hz]
  unfold uc
  fun_prop (disch :=
    apply mul_ne_zero <;> apply Complex.ne_zero_of_re_pos <;>
    simp [Complex.mul_re, Complex.div_ofNat_re] <;> linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem jTerm_diff (k : ℕ) : DifferentiableOn ℂ (jTerm k) jDisc := by
  intro z hz
  have hw : DifferentiableAt ℂ (fun w => Wc w k) z := by
    induction k with
    | zero => exact differentiableAt_const _
    | succ k ih => exact (uc_diff k z hz).mul ih
  exact ((differentiableAt_id.const_add (2*(k:ℂ))).mul hw).differentiableWithinAt

private theorem Wc_real (x : ℝ) (k : ℕ) : Wc x k = (W x k : ℂ) := by
  induction k with
  | zero => simp [Wc, W, poch]
  | succ k ih => simp [Wc, W_succ_all, ih, uc, u]

private theorem jTerm_real (k : ℕ) :
    (fun x : ℝ => (jTerm k x).re) = fun x => (2*(k:ℝ)+x) * W x k := by
  ext x
  simp [jTerm, Wc_real, Complex.mul_re]

private theorem jSum_real : (fun x : ℝ => (jSum x).re) = J := by
  funext x
  have h : jSum x = (J x : ℂ) := by
    simp [jSum, J, Complex.ofReal_tsum, jTerm, Wc_real]
  exact congrArg Complex.re h

private theorem jAnalytic : AnalyticAt ℂ jSum 0 :=
  (jUniform.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_sum fun n _ => jTerm_diff n) jDisc_open).analyticAt
      (jDisc_open.mem_nhds jDisc_zero)

/-- The initial row has the two derivatives required for its Taylor remainder. -/
theorem J_smooth : ContDiffAt ℝ 2 J 0 := by
  have h : ContDiffAt ℂ 2 jSum ↑(0 : ℝ) := by
    simpa only [Complex.ofReal_zero] using
      jAnalytic.contDiffAt (n := 2)
  simpa only [jSum_real] using h.real_of_complex

/-- Termwise differentiation at zero in the initial row. -/
theorem J_diff_sum :
    HasSum (fun k : ℕ => deriv (fun t : ℝ => (2*k+t)*W t k) 0) (deriv J 0) := by
  have hc := hasSum_iterated jDisc_open jTerm_diff
    jUniform jDisc_zero 1
  have ht (k : ℕ) : (iteratedDeriv 1 (jTerm k) 0).re =
      deriv (fun t : ℝ => (2*k+t)*W t k) 0 := by
    rw [← iterated_re ((jTerm_diff k).analyticAt (jDisc_open.mem_nhds jDisc_zero)),
      jTerm_real, iteratedDeriv_one]
  have hs := Complex.hasSum_re hc
  rw [← iterated_re jAnalytic, jSum_real, iteratedDeriv_one] at hs
  simpa only [ht] using hs

end Sun524
