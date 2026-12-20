import Sun524.Weights
import Sun524.Shifts
import Sun524.Reflection

/-!
# Gamma representation for the limiting row

The descending factor in this formula may cross a pole of the gamma function.
Its reciprocal recurrence holds there as well, since the reciprocal is zero.
-/

open Real
namespace Sun524

theorem poch_gamma (a : ℝ) (ha : 0 < a) (n : ℕ) :
    poch a n = Gamma (a+n) / Gamma a := by
  induction n with
  | zero => simp [poch, div_self (by positivity : Gamma a ≠ 0)]
  | succ n ih =>
    rw [poch_succ, ih, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity)]
    ring

private theorem gamma_down (b y : ℝ) : b / Gamma (y+1) * y = b / Gamma y := by
  by_cases hy : y = 0
  · simp [hy, Gamma_zero]
  rw [Gamma_add_one hy, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hy]

private theorem descending (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    poch (1/2-x) m = (-1:ℝ)^m * (Gamma (x+1/2) / Gamma (x-m+1/2)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, sub_zero, div_self (by positivity : Gamma (x+1/2) ≠ 0)]
    simp [poch]
  | succ m ih =>
    have h := gamma_down (Gamma (x+1/2)) (x-((m:ℝ)+1)+1/2)
    rw [show x-((m:ℝ)+1)+1/2+1 = x-m+1/2 by ring] at h
    rw [poch_succ, ih, Nat.cast_succ, pow_succ, ← h]
    ring

private theorem descending_even (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    poch (1/2-x) (2*k) = Gamma (x+1/2) / Gamma (x-2*k+1/2) := by
  rw [descending x hx, pow_mul]
  norm_num

/-- Equation Fgamma, including the indices where the descending product vanishes. -/
theorem F_gamma (x : ℝ) (hx : 2 ≤ x) (k : ℕ) :
    F x k = K x * (x+2*k) / ((x+k-1/2)^2 * ((k:ℝ)+1/2)^2) *
      (Gamma (x+k+1/2)^4 / (Gamma ((k:ℝ)+1/2)^4 * Gamma (x-2*k+1/2) *
        Gamma (3*x+2*k+1/2))) := by
  have hx' : 0 < x := by linarith
  have hxk : 0 < x+k-1/2 := by linarith [show 0 ≤ (k:ℝ) by positivity]
  have hm := poch_down (x-1/2) k (by linarith)
  rw [show x-1/2+1 = x+1/2 by ring, show x-1/2+(k:ℝ) = x+k-1/2 by ring] at hm
  have hp := poch_up (1/2) k (by norm_num)
  rw [add_comm (1/2:ℝ) 1] at hp
  unfold F W K
  rw [B_duplication x hx'.le, descending_even x hx'.le, hm, hp,
    poch_gamma (x+1/2) (by positivity), poch_gamma (1/2) (by norm_num),
    poch_gamma (1/2+3*x) (by positivity), Gamma_one_half_eq,
    Nat.cast_mul, Nat.cast_ofNat, show x+1/2+(k:ℝ) = x+k+1/2 by ring,
    show 1/2+3*x+2*(k:ℝ) = 3*x+2*k+1/2 by ring, add_comm (1/2:ℝ) (3*x),
    add_comm (1/2:ℝ) (k:ℝ), add_comm (2*(k:ℝ)) x,
    show 4*π*√π = 4*(√π)^3 by rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]; ring]
  field_simp
  ring

end Sun524
