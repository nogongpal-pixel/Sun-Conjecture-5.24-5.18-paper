import Sun524.CoeffDefs
import Sun524.Legendre

/-! # From paired moments to the regularized Legendre series -/

namespace Sun524

open Real

/-- The odd index `2k+1` corresponds to the term with `m = k+1` in Section 6. -/
private theorem paired_odd (k : ℕ) :
    (4/π^2) * (coeff (2*k+1) * (fVal (2*k+1) + hVal (2*k+1))) =
      (2 * ((k : ℝ) + 1) - 1/2) * Gamma (k+1)^4 / Gamma (k+1+1/2)^4 -
      2 / (k+1-1/4) := by
  simp only [coeff, fVal, hVal, if_pos (odd_two_mul_add_one k),
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2*(k : ℝ)+1+1)/2 = k+1 by ring, show (2*(k : ℝ)+1+2)/2 = k+1+1/2 by ring]
  have hg := Gamma_pos_of_pos (show 0 < (k : ℝ)+1+1/2 by positivity)
  rw [show (k : ℝ)+1-1/4 = (2*k+1+1/2)/2 by ring]
  field_simp
  ring

/-- Removing the zero even moments and rescaling the paired sum gives the
Legendre identity used to evaluate the finite part. -/
theorem legendre_of_parseval
    (h : HasSum (fun n : ℕ => coeff n * (fVal n + hVal n)) (Real.pi^3/4 - 7*zeta3)) :
    LegendreIdentity := by
  let f (n : ℕ) := coeff n * (fVal n + hVal n)
  have he : HasSum (fun k : ℕ => f (2*k)) 0 := by
    apply hasSum_zero.congr_fun
    intro k
    have hn := Nat.not_odd_iff_even.mpr (even_two_mul k)
    simp [f, coeff, fVal, hVal, hn]
  have ho : Summable (fun k : ℕ => f (2*k+1)) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k+1) (by intro i j hij; dsimp at hij; omega)
  have hv := (HasSum.even_add_odd (f := f) he ho.hasSum).unique h
  rw [zero_add] at hv
  have hs := ho.hasSum.mul_left (4/π^2)
  rw [hv, show 4 / π^2 * (π^3/4 - 7*zeta3) = π - 28*zeta3/π^2 by field_simp; ring] at hs
  exact hs.congr_fun fun k => (paired_odd k).symm

end Sun524
