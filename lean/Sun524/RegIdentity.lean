import Sun524.RegDefs
import Sun524.FGamma

/-! # Exact factorization of the regularized summand -/

namespace Sun524
open Real

theorem kernel_product (m t : ℝ) (hm : 1 ≤ m) (ht : t < 1/16) :
    m^(-1-4*t) * exp (logCorr m t) =
      (2*m-t-1/2)/2 * (Gamma (m-t) / Gamma (m+1/2))^4 := by
  have hm' : 0 < m := by linarith
  rw [rpow_def_of_pos hm', ← exp_add, logCorr, log_mul (by norm_num) hm'.ne']
  have hg : 0 < Gamma (m-t) := Gamma_pos_of_pos (by linarith)
  have hq : 0 < 2*m-t-1/2 := by linarith
  rw [← log_injOn_pos.eq_iff (exp_pos _) (Set.mem_Ioi.mpr (by positivity)), log_exp,
    log_mul (by positivity) (by positivity),
    log_div hq.ne' (by norm_num), log_pow, log_div hg.ne' (by positivity)]
  ring

/-- Remove the gamma factors independent of the index from the regularized sum. -/
theorem regTerm_eq (k : ℕ) {t : ℝ} (ht : t < 1/16) :
    regTerm t k = 2*Real.pi^2 / Real.Gamma (1-t)^4 * regKernel ((k:ℝ)+1) t := by
  rw [regTerm, regKernel, mul_sub, kernel_product ((k:ℝ)+1) t (by simp) ht, mul_one,
    show -1-4*t = -(1+4*t) by ring, rpow_neg (by positivity), mul_sub, ← div_eq_mul_inv,
    sub_left_inj, mTerm, poch_gamma _ (by linarith : 0 < 1-t),
    poch_gamma _ (by norm_num : (0:ℝ) < 1/2), Gamma_one_half_eq, Nat.cast_succ,
    show 1 - t + (k:ℝ) = k+1-t by ring, add_comm (1/2:ℝ) ((k:ℝ)+1),
    div_div_div_comm, div_pow, div_pow (Gamma (1 - t)),
    show (Real.sqrt π)^4 = π^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt pi_pos.le],
    div_div_eq_mul_div]
  ring

end Sun524
