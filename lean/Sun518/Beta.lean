import Sun518.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Coefficients and the radial integral

Section 2 of the paper. The affine substitution `U = 2v - 1` on the symmetric
interval gives the same beta integral without a separate use of duplication.
-/

open Real intervalIntegral

namespace Sun518

theorem a_pos (x : ℝ) (hx : 0 ≤ x) : 0 < a x := by
  unfold a
  positivity

theorem J_pos (t : ℝ) (ht : 0 ≤ t) : 0 < J t := by
  unfold J
  positivity

theorem b_pos (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : 0 < b t n :=
  div_pos (a_pos _ (by positivity)) (J_pos t ht)

theorem J_eq (t : ℝ) : J t = 1728^t * a t := by
  unfold J a
  rw [mul_assoc ((1728:ℝ)^t)]
  field_simp

theorem b_zero (t : ℝ) (ht : 0 ≤ t) : b t 0 = (1728:ℝ)^(-t) := by
  have ha := a_pos t ht
  rw [b, Nat.cast_zero, zero_add, J_eq, rpow_neg (by norm_num)]
  field_simp

private theorem gamma_shift_three (y : ℝ) (hy : 0 ≤ y) :
    Gamma (y+4) = (y+3) * ((y+2) * ((y+1) * Gamma (y+1))) := by
  rw [← Gamma_add_one (s := y+1) (by positivity),
    show y+1+1 = y+2 by ring, ← Gamma_add_one (s := y+2) (by positivity),
    show y+2+1 = y+3 by ring, ← Gamma_add_one (s := y+3) (by positivity)]
  ring_nf

theorem a_recurrence (x : ℝ) (hx : 0 ≤ x) : (x+1)^3 * a (x+1) = A x * a x := by
  unfold a A
  rw [show 6*(x+1)+1 = (6*x+3)+4 by ring, gamma_shift_three _ (by positivity),
    show 6*x+3+1 = 6*x+4 by ring, gamma_shift_three _ (by positivity),
    show 3*(x+1)+1 = 3*x+4 by ring, gamma_shift_three _ (by positivity),
    Gamma_add_one (s := x+1) (by positivity), rpow_add_one (by norm_num)]
  field_simp
  ring

theorem b_recurrence (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ((n:ℝ)+t+1)^3 * b t (n+1) = A (n+t) * b t n := by
  rw [b, b, Nat.cast_succ, add_right_comm (n:ℝ) 1 t,
    ← mul_div_assoc, a_recurrence _ (by positivity), mul_div_assoc]

theorem b_le_one (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : b t n ≤ 1 := by
  induction n with
  | zero =>
    rw [b_zero t ht, rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) ht)
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+t+1)^3)
    rw [b_recurrence t ht, mul_one]
    have hA : A (n+t) ≤ ((n:ℝ)+t+1)^3 := by
      unfold A
      nlinarith [sq_nonneg ((n:ℝ)+t)]
    exact (mul_le_of_le_one_right (by unfold A; positivity) ih).trans hA

theorem w_rec (t q : ℝ) (ht : 0 ≤ t) (hq : 0 < q) (n : ℕ) :
    q * A (n+t) * w t q n = ((n:ℝ)+t+1)^3 * w t q (n+1) := by
  rw [w, w, Nat.cast_succ, add_right_comm (n:ℝ) 1 t,
    rpow_add_one hq.ne', ← mul_assoc _ (b t (n+1)), b_recurrence t ht]
  ring

theorem w_zero (t q : ℝ) (ht : 0 ≤ t) (hq : 0 < q) :
    w t q 0 = Real.exp (t * L q) := by
  rw [w, b_zero t ht, Nat.cast_zero, zero_add, rpow_neg (by norm_num),
    inv_mul_eq_div, ← div_rpow hq.le (by norm_num), rpow_def_of_pos (by positivity),
    L, mul_comm]

private theorem symmetric_beta (y : ℝ) (hy : 0 ≤ y) :
    (∫ v in (0:ℝ)..1, v^y * (1-v)^y) = Gamma (y+1)^2 / Gamma (2*y+2) := by
  apply Complex.ofReal_injective
  have hpos : 0 < ((↑(y+1) : ℂ)).re := by simpa using (by positivity : 0 < y+1)
  rw [← integral_ofReal, sq, show 2*y+2 = (y+1)+(y+1) by ring, Complex.ofReal_div,
    Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add (y+1) (y+1),
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ hpos hpos, Complex.betaIntegral]
  apply integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hv.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hv.2), Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub, add_sub_cancel_right]

private theorem affine_beta (y : ℝ) (hy : 0 ≤ y) :
    (∫ U in (0:ℝ)..1, (1-U^2)^y) = (4:ℝ)^y * (∫ v in (0:ℝ)..1, v^y * (1-v)^y) := by
  let f : ℝ → ℝ := fun U => (1-U^2)^y
  have hc : Continuous f :=
    (show Continuous (fun U : ℝ => 1-U^2) by fun_prop).rpow_const fun _ => Or.inr hy
  have he : (∫ U in (-1:ℝ)..0, f U) = ∫ U in (0:ℝ)..1, f U := by
    simpa [f] using (integral_comp_neg (a := 0) (b := 1) f).symm
  have hsub := integral_comp_mul_sub (a := 0) (b := 1) f (by norm_num : (2:ℝ) ≠ 0) 1
  norm_num only [mul_zero, zero_sub, mul_one, show (2:ℝ)-1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), he] at hsub
  calc
    _ = ∫ v in (0:ℝ)..1, f (2*v-1) := by rw [hsub]; change (∫ U in (0:ℝ)..1, f U) = _; ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have h := sub_nonneg.mpr hv.2
      dsimp only [f]
      rw [show 1-(2*v-1)^2 = 4*(v*(1-v)) by ring,
        mul_rpow (by norm_num) (mul_nonneg hv.1 h), mul_rpow hv.1 h]

theorem beta_integral (x : ℝ) (hx : 0 ≤ x) :
    (∫ U in (0:ℝ)..1, (1-U^2)^(3*x)) = 4^(3*x) * Gamma (3*x+1)^2 / Gamma (6*x+2) := by
  rw [affine_beta _ (by positivity), symmetric_beta _ (by positivity),
    show 2*(3*x)+2 = 6*x+2 by ring, mul_div_assoc]

private theorem rho_scale (x : ℝ) :
    rho^x = ((1728:ℝ)^x)^2 / (4^(3*x) * 10^(6*x)) := by
  rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, show (6:ℝ) = (↑(6:ℕ) : ℝ) by norm_num,
    rpow_natCast_mul (by norm_num), rpow_natCast_mul (by norm_num),
    ← mul_rpow (by norm_num) (by norm_num), ← rpow_mul_natCast (by norm_num),
    mul_comm x, rpow_natCast_mul (by norm_num), ← div_rpow (by norm_num) (by norm_num)]
  norm_num [rho]

theorem radial_factor (x : ℝ) (hx : 0 ≤ x) :
    a x ^ 2 * Q x * rho^x * (∫ U in (0:ℝ)..1, (1-U^2)^(3*x)) = g x := by
  rw [beta_integral x hx, rho_scale, show 6*x+2 = 6*x+1+1 by ring,
    Gamma_add_one (by positivity : 6*x+1 ≠ 0)]
  unfold a Q g B
  field_simp

theorem radial_term (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∫ U in (0:ℝ)..1, b t n ^ 2 * Q (n+t) * (rho * (1-U^2)^3)^((n:ℝ)+t)) =
      g (n+t) / J t ^ 2 := by
  let x : ℝ := n+t
  have hx : 0 ≤ x := by unfold x; positivity
  calc
    _ = (b t n ^ 2 * Q x * rho^x) * (∫ U in (0:ℝ)..1, (1-U^2)^(3*x)) := by
      rw [← integral_const_mul]
      apply integral_congr
      intro U hU
      rw [Set.uIcc_of_le zero_le_one] at hU
      have h : 0 ≤ 1-U^2 := sub_nonneg.mpr (pow_le_one₀ hU.1 hU.2)
      dsimp only [x]
      rw [mul_rpow (by unfold rho; positivity) (pow_nonneg h 3),
        show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, rpow_natCast_mul h, mul_assoc _ (rho^_)]
    _ = _ := by
      rw [← radial_factor x hx, b]
      dsimp only [x]
      ring

end Sun518
