import Sun518.Geometry
import Sun518.Beta
import Sun518.Certificates

/-! # Differentiation of one weighted pairing

Each of the two summands in `cell_deriv` is a finite difference, in
the first or second index. The formula extends through `h = 512`.
-/

noncomputable section
open Finset
namespace Sun518

def flux (t q : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+t)^3 * w t q n

theorem flux_succ {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (n : ℕ) :
    flux t q (n+1) = q * A (n+t) * w t q n := by
  rw [w_rec t q ht hq, flux, Nat.cast_succ, add_right_comm (n:ℝ) 1 t]

theorem weight_deriv {q : ℝ → ℝ} {l h : ℝ}
    (hq : 0 < q h) (dq : HasDerivAt q (l * q h) h) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => w t (q s) n) (((n:ℝ)+t) * l * w t (q h) n) h := by
  refine ((dq.rpow_const (p := (n:ℝ)+t) (.inl hq.ne')).const_mul (b t n)).congr_deriv ?_
  rw [w, Real.rpow_sub_one hq.ne']
  field_simp

theorem cell_deriv {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 64 ≤ h) (m n : ℕ) :
    HasDerivAt (fun z => w s (r z) m * w t (p z) n * R z (m+s) (n+t))
      (4*lr h/M h * (flux s (r h) m - flux s (r h) (m+1)) * w t (p h) n
        + M h * lp h * w s (r h) m * (flux t (p h) n - flux t (p h) (n+1))) h := by
  refine (((weight_deriv (r_pos h hh) (r_deriv h hh) s m).fun_mul
    (weight_deriv (p_pos h hh) (p_deriv h hh) t n)).fun_mul
    (R_deriv h (m+s) (n+t) hh)).congr_deriv ?_
  rw [flux_succ hs (r_pos h hh), flux_succ ht (p_pos h hh), flux, flux]
  ring

end Sun518
