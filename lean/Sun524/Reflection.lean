import Sun524.WZDefs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The gamma constant in the upper boundary of Section 2 -/

namespace Sun524
open Real

private theorem gamma_double (x : ℝ) :
    Gamma (2*x+1) = (4:ℝ)^x * (Gamma (x+1/2) * Gamma (x+1)) / √π := by
  have h := Gamma_mul_Gamma_add_half (x+1/2)
  have hpow : (2:ℝ)^(2*x) = (4:ℝ)^x := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [show x+1/2+1/2 = x+1 by ring, show 2*(x+1/2) = 2*x+1 by ring,
      show 1-(2*x+1) = -(2*x) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      hpow] at h
  rw [h]
  field_simp

/-- The first equality of (1.4), using seven factors of the square root of π. -/
theorem B_duplication (x : ℝ) (hx : 0 ≤ x) :
    B x = (4:ℝ)^x * Gamma (x+1/2)^8 / ((√π)^7 * Gamma (x+1)^5 * Gamma (3*x+1/2)) := by
  have h256 : (256:ℝ)^x = ((4:ℝ)^x)^4 := by
    rw [Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have h3 : (4:ℝ)^(3*x) = ((4:ℝ)^x)^3 := by
    rw [show 3*x = x*(↑(3:ℕ):ℝ) by norm_num; ring,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
  unfold B
  rw [gamma_double x, show 6*x = 2*(3*x) by ring, gamma_double (3*x), h256, h3]
  field_simp

/-- Euler reflection in reciprocal form also holds at the poles of the second factor. -/
private theorem reciprocal_reflection (x : ℝ) (hx : 0 < x) :
    (Gamma (1/2-x))⁻¹ = Gamma (x+1/2) * (cos (π*x) / (√π)^2) := by
  have h := Gamma_mul_Gamma_one_sub (x+1/2)
  rw [show 1-(x+1/2) = 1/2-x by ring, show π*(x+1/2) = π*x+π/2 by ring,
    sin_add_pi_div_two] at h
  rw [Real.sq_sqrt Real.pi_pos.le, ← inv_div π (cos (π*x)), ← h, mul_inv,
    mul_inv_cancel_left₀ (show Gamma (x+1/2) ≠ 0 by positivity)]

/-- Evaluate the upper boundary constant before taking the leading coefficient of `D`. -/
theorem reflect_constant (x : ℝ) (hx : 0 < x) (hne : ∀ m : ℕ, x ≠ (m:ℝ)+1/2) :
    B x * (2:ℝ)^(-4*x) * (Real.Gamma (1/2+3*x) / Real.Gamma (1/2-x)) *
      ((Real.Gamma (1/2) * Real.Gamma (1+1/2)) /
        (Real.Gamma (x+1/2) * Real.Gamma (x-1/2)))^2 = (2*x-1)^2/16 * C x := by
  have hm : x-1/2 ≠ 0 := sub_ne_zero.mpr (by simpa using hne 0)
  have hrec : Gamma (x-1/2) = Gamma (x+1/2) / (x-1/2) := by
    rw [eq_div_iff hm, mul_comm, ← Gamma_add_one hm, show x-1/2+1 = x+1/2 by ring]
  have hpow : (2:ℝ)^(-4*x) = (((4:ℝ)^x)^2)⁻¹ := by
    rw [neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) 4 x,
      Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  unfold C A
  rw [B_duplication x hx.le, hpow, add_comm (1/2:ℝ) (3*x),
    div_eq_mul_inv _ (Gamma (1/2-x)), reciprocal_reflection x hx,
    add_comm (1:ℝ) (1/2), Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Gamma_one_half_eq, hrec, add_comm (1:ℝ) x, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  field_simp
  ring1

end Sun524
