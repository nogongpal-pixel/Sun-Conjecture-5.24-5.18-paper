import Sun524.RegDefs
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A uniform estimate for the normalized logarithmic derivative

Convexity of `log Γ` compares the derivative to the slopes between adjacent
arguments. This controls the differentiated subtraction without differentiating
an asymptotic estimate.
-/

noncomputable section
open Filter Real Set
open scoped Topology

namespace Sun524

private def lg : ℝ → ℝ := log ∘ Gamma

private theorem lg_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ lg x :=
  (Real.differentiableAt_Gamma fun n => ((neg_nonpos.mpr n.cast_nonneg).trans_lt hx).ne').log
    (Gamma_pos_of_pos hx).ne'

private theorem lg_succ {x : ℝ} (hx : 0 < x) : lg (x+1) = lg x + log x := by
  simp only [lg, Function.comp_apply, Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

private theorem lg_deriv_bounds {x : ℝ} (hx : 0 < x) :
    log x - 1/x ≤ deriv lg x ∧ deriv lg x ≤ log x := by
  have hc : ConvexOn ℝ (Ioi 0) lg := convexOn_log_Gamma
  have h1 : 0 < x+1 := by positivity
  have he : deriv lg (x+1) = deriv lg x + 1/x := by
    rw [← deriv_comp_add_const, one_div, ← deriv_log,
      ← deriv_add (lg_diff hx) (differentiableAt_log hx.ne')]
    apply EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds hx] with t ht using lg_succ ht
  have hs : slope lg x (x+1) = log x := by
    rw [slope_def_field, lg_succ hx]
    ring
  constructor
  · rw [sub_le_iff_le_add, ← he, ← hs]
    exact hc.slope_le_deriv hx h1 (by linarith) (lg_diff h1)
  · rw [← hs]
    exact hc.deriv_le_slope hx h1 (by linarith) (lg_diff hx)

private theorem lg_error {m t : ℝ} (hm : 1 ≤ m) (ht : t ∈ Icc (-(1/2)) (1/16)) :
    |log m - deriv lg (m-t)| ≤ 4/m := by
  have hp : 0 < m := by linarith
  have hx : 0 < m-t := by linarith [ht.2]
  obtain ⟨hlo, hhi⟩ := lg_deriv_bounds hx
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := log_le_sub_one_of_pos (div_pos hp hx)
    rw [log_div hp.ne' hx.ne'] at h
    have hb : m/(m-t) - 1 + 1/(m-t) ≤ 4/m := by
      field_simp
      nlinarith [ht.2]
    linarith
  · have h := log_le_sub_one_of_pos (div_pos hx hp)
    rw [log_div hx.ne' hp.ne'] at h
    have hb : (m-t)/m - 1 ≤ 4/m := by
      field_simp
      linarith [ht.1]
    linarith

private theorem logCorr_hasDerivAt {m t : ℝ} (hm : 1 ≤ m) (ht : t ∈ Icc (-(1/2)) (1/16)) :
    HasDerivAt (logCorr m) (-1/(2*m-t-1/2) + 4*(log m - deriv lg (m-t))) t := by
  have hx : 0 < m-t := by linarith [ht.2]
  have hy : 0 < 2*m-t-1/2 := by linarith [ht.2]
  have h₁ := ((((hasDerivAt_id' t).const_sub (2*m)).sub_const (1/2)).log hy.ne').sub_const
    (log (2*m))
  have h₂ := ((lg_diff hx).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub m)).sub_const
    (lg (m+1/2))
  have h₃ := ((hasDerivAt_id' t).const_add (1/2)).mul_const (log m)
  exact (h₁.fun_add ((h₂.fun_add h₃).const_mul 4)).congr_deriv (by ring)

theorem logCorr_diff {m t : ℝ} (hm : 1 ≤ m) (ht : t ∈ Icc (-(1/2)) (1/16)) :
    DifferentiableAt ℝ (logCorr m) t := (logCorr_hasDerivAt hm ht).differentiableAt

theorem logCorr_deriv_bound {m t : ℝ} (hm : 1 ≤ m) (ht : t ∈ Icc (-(1/2)) (1/16)) :
    |deriv (logCorr m) t| ≤ 17/m := by
  have hp : 0 < m := by linarith
  have hy : m ≤ 2*m-t-1/2 := by linarith [ht.2]
  rw [(logCorr_hasDerivAt hm ht).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_neg, abs_one, abs_of_pos (hp.trans_le hy), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ 1/m + 4*(4/m) := by
      exact add_le_add (one_div_le_one_div_of_le hp hy) (mul_le_mul_of_nonneg_left
        (lg_error hm ht) (by norm_num))
    _ = 17/m := by ring

theorem logCorr_bound {m t : ℝ} (hm : 1 ≤ m) (ht : t ∈ Ioo (-(1/16)) (1/16)) :
    |logCorr m t| ≤ 17/m := by
  have hlt : -(1/2) < t := by linarith [ht.1]
  have hd : ∀ x ∈ Icc (-(1/2)) t, DifferentiableAt ℝ (logCorr m) x :=
    fun x hx => logCorr_diff hm ⟨hx.1, hx.2.trans ht.2.le⟩
  have h₀ : logCorr m (-(1/2)) = 0 := by
    unfold logCorr
    rw [show 2*m - -(1/2) - 1/2 = 2*m by ring]
    simp
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (logCorr m) hlt
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  rw [h₀, sub_zero, eq_div_iff (sub_pos.mpr hlt).ne'] at he
  rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ht.2])).trans
    (logCorr_deriv_bound hm ⟨hc.1.le, (hc.2.trans ht.2).le⟩)

end Sun524
