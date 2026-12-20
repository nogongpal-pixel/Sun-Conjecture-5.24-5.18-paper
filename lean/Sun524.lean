import Sun524.Conclusion
import Sun524.Row
import Sun524.Evaluation
import Sun524.Moments
import Sun524.ComplexExpansion
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Sun's Conjecture 5.24

Theorems in this file have no mathematical hypotheses.
See `Sun524/Defs.lean` for the gamma quotient and `Audit.lean` for an
independent restatement using only Mathlib notation.
-/

namespace Sun524

/-- The series used throughout is the value of Mathlib's Riemann zeta at 3. -/
theorem zeta3_eq : (zeta3 : ℂ) = riemannZeta 3 := by
  simp only [zeta3, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow
    (s := 3) (by norm_num), Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast]
  norm_cast

/-- The comparison expansion follows from the bilateral evaluation and
the regularized odd Legendre moments. -/
theorem companion_expansion : CompanionExpansion :=
  companion bilateral_evaluation legendre_identity

theorem real_expansion : Expansion :=
  expansion_of_companion row_limit companion_expansion

/-- Holomorphy and the expansion with a sixth-order error on a complex neighborhood. -/
theorem main_expansion : AnalyticAt ℂ Sc 0 ∧ ComplexExpansion :=
  ⟨analytic_Sc, complex_expansion real_expansion⟩

/-- Sun, Conjecture 5.24, equations (5.37) and (5.38). -/
theorem sun_conjecture_5_24 : Conjecture524 :=
  of_expansion real_expansion

/-- In particular the fifth derivative sum is exactly −30240 ζ(3). -/
theorem fifth_sum :
    HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-30240 * (riemannZeta 3).re) :=
  by simpa only [← zeta3_eq, Complex.ofReal_re] using sun_conjecture_5_24.2.2.2.2

end Sun524
