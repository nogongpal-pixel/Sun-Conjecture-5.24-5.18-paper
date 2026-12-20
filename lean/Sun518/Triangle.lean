import Sun518.TriDefs
import Sun518.Cell

/-! # Finite triangular summation (Section 4)

We keep the boundary at the truncation index `N`. This allows the limit
to be taken after integration, without differentiating an infinite sum.
-/

noncomputable section
open Finset
namespace Sun518

/-- The unpaired term from the column sum at the upper edge. -/
private def topTerm (t h : ℝ) (N : ℕ) : ℝ :=
  4*lr h/M h * flux t (r h) N * (∑ n ∈ range N, w t (p h) n)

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

private theorem row_deriv {t h : ℝ} (ht : 0 < t) (hh : 64 ≤ h) (m : ℕ) :
    HasDerivAt (fun s => (∑ n ∈ range (m+1), cell t s m n) + diag t s m)
      (t^3 * Real.exp (t*L (p h)) * lp h * M h * w t (r h) m
        - Up h / 375 * (b t m ^ 2 * (r h * p h) ^ ((m:ℝ) + t) * Q (m+t))
        + (topTerm t h m - topTerm t h (m+1))) h := by
  convert (HasDerivAt.fun_sum (u := range (m+1)) (fun n _ => cell_deriv ht.le ht.le hh m n)).add
    (diag_deriv ht hh m) using 1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub', topTerm, topTerm, sum_range_succ,
    flux.eq_def t (p h) 0, Nat.cast_zero, zero_add, w_zero _ _ ht.le (p_pos h hh)]
  ring

/-- The two finite telescoping sums leave the diagonal, the lower edge
and a correction from the top edge. -/
theorem tri_deriv {t h : ℝ} (ht : 0 < t) (hh : 64 ≤ h) (N : ℕ) :
    HasDerivAt (fun s => tri t s N)
      (t^3 * Real.exp (t*L (p h)) * lp h * M h * (∑ m ∈ range N, w t (r h) m)
        - Up h / 375 * (∑ m ∈ range N, b t m ^ 2 * (r h * p h) ^ ((m:ℝ) + t) * Q (m+t))
        - 4*lr h/M h * ((N:ℝ)+t)^3 * w t (r h) N * (∑ n ∈ range N, w t (p h) n)) h := by
  convert HasDerivAt.fun_sum (u := range N) (fun m _ => row_deriv ht hh m) using 1
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub']
  simp [topTerm, flux, sub_eq_add_neg, mul_assoc]

private theorem symmetric_sum (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (N : ℕ) :
    ∑ m ∈ range N, ((∑ n ∈ range (m+1), f m n) + -(1/2) * f m m) =
      1/2 * ∑ m ∈ range N, ∑ n ∈ range N, f m n := by
  induction N
  case succ N ih =>
    simp only [sum_range_succ _ N, sum_add_distrib (s := range N) (g := fun m => f m N)]
    rw [ih, sum_congr (s₁ := range N) rfl (fun i _ => hf i N)]
    ring
  case zero => simp

/-- At the common point the diagonal correction makes a half-weighted square. -/
theorem tri_64 (t : ℝ) (N : ℕ) :
    tri t 64 N = 1 / 2 * ∑ m ∈ range N, ∑ n ∈ range N,
      w t u m * w t u n * R 64 (m+t) (n+t) := by
  simp only [tri, cell, diag, r64, p64, k64, mul_left_comm _ (-(1/2) : ℝ)]
  refine symmetric_sum (fun m n => w t u m * w t u n * R 64 (m+t) (n+t)) (fun i j => ?_) N
  simp only [R64]
  ring

end Sun518
