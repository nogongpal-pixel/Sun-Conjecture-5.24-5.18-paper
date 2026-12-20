import Manuscript.GreenR
import Sun518.TriDefs
import Sun518.Cell

/-! # The two finite telescoping sums of Section 4

The two differences come from the Green identity applied to a weighted
cell. Sum the first one down the columns and the second one along the
rows. The diagonal correction cancels the inner endpoints of both sums.
-/
noncomputable section
open Finset
namespace Sun518.MS

/-- For column `n`, the first index runs from `n` to `N-1`. -/
private theorem columns (a b : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range N, ∑ n ∈ range (m+1), (a m-a (m+1)) * b n) =
      ∑ n ∈ range N, (a n-a N) * b n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, ← add_assoc,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun n _ => by ring

private theorem diag_deriv {t h : ℝ} (ht : 0 < t) (hh : 64 ≤ h) (m : ℕ) :
    HasDerivAt (fun s => diag t s m)
      (-(Up h / 375) * (b t m ^ 2 * (r h * p h) ^ ((m:ℝ) + t) * Q (m+t))
        - 4*lr h/M h * flux t (r h) m * w t (p h) m
        + M h * lp h * w t (r h) m * flux t (p h) (m+1)) h := by
  refine (((weight_deriv (r_pos h hh) (r_deriv h hh) t m).fun_mul
    (weight_deriv (p_pos h hh) (p_deriv h hh) t m)).fun_mul
    (k_deriv h (m+t) hh)).congr_deriv ?_
  rw [flux_succ ht.le (p_pos h hh), flux, w, w, Real.mul_rpow (r_pos h hh).le (p_pos h hh).le]
  ring


private theorem weighted_green {t h : ℝ} (ht : 0 < t) (hh : 64 ≤ h) (m n : ℕ) :
    HasDerivAt (fun z => cell t z m n)
      ((4*lr h/M h * flux t (r h) m - 4*lr h/M h * flux t (r h) (m+1)) * w t (p h) n
        + M h * lp h * w t (r h) m * (flux t (p h) n - flux t (p h) (n+1))) h := by
  refine (((weight_deriv (r_pos h hh) (r_deriv h hh) t m).fun_mul
    (weight_deriv (p_pos h hh) (p_deriv h hh) t n)).fun_mul
    (R_green h (m+t) (n+t) hh)).congr_deriv ?_
  rw [flux_succ ht.le (r_pos h hh), flux_succ ht.le (p_pos h hh), flux, flux]
  ring

/-- The finite triangle leaves the radial series, the lower edge and
the upper boundary at the truncation index. -/
theorem triangle_deriv {t h : ℝ} (ht : 0 < t) (hh : 64 ≤ h) (N : ℕ) :
    HasDerivAt (fun s => tri t s N)
      (t^3 * Real.exp (t*L (p h)) * lp h * M h * (∑ m ∈ range N, w t (r h) m)
        - Up h / 375 * (∑ m ∈ range N, b t m ^ 2 * (r h * p h) ^ ((m:ℝ) + t) * Q (m+t))
        - 4*lr h/M h * ((N:ℝ)+t)^3 * w t (r h) N * (∑ n ∈ range N, w t (p h) n)) h := by
  refine (HasDerivAt.fun_sum (u := range N) (fun m _ =>
    (HasDerivAt.fun_sum (u := range (m+1)) (fun n _ => weighted_green ht hh m n)).add
      (diag_deriv ht hh m))).congr_deriv ?_
  simp only [sum_add_distrib]
  rw [columns]
  simp only [← mul_sum, sum_range_sub']
  rw [flux.eq_def t (p h) 0, Nat.cast_zero, zero_add, w_zero _ _ ht.le (p_pos h hh)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [flux.eq_def t (r h) N]
  ring

end Sun518.MS
