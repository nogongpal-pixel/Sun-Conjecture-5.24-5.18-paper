import Sun518.Bridge
import Sun518.Flux
import Sun518.Control
import Sun518.ComplexExpansion
import Sun518.Harmonic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # The shifted Almkvist–Guillera series and Sun's Conjecture 5.18

The proofs here have no mathematical hypotheses. See `Audit518.lean` for a
standalone restatement and `Sun518/README.md` for the proof strategy.
-/

namespace Sun518

theorem zeta3_eq : (zeta3 : ℂ) = riemannZeta 3 := by
  simp only [zeta3, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow
    (s := 3) (by norm_num), Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast]
  norm_cast

/-- The real expansion follows from two limits and the estimates for the remainders. -/
theorem real_expansion : Expansion :=
  expansion_of_flux box_limit tri_limit CX_control IX_control

/-- The main theorem, with a sixth-order remainder for complex shifts. -/
theorem main_expansion : AnalyticAt ℂ Sc 0 ∧ ComplexExpansion :=
  ⟨analytic_Sc, complex_expansion real_expansion⟩

/-- Sun, Conjecture 5.18, equations (5.25)–(5.26). -/
theorem sun_conjecture_5_18 : Conjecture518 :=
  of_expansion real_expansion

theorem fifth_sum :
    HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-6510000 * (riemannZeta 3).re) := by
  simpa only [← zeta3_eq, Complex.ofReal_re] using sun_conjecture_5_18.2.2.2.2

/-- The harmonic-number corollary, Sun's Conjecture 60(i). -/
theorem harmonic_identity :
    HasSum (fun n : ℕ => ((6*n).factorial:ℝ) / (10^(6*n) * (n.factorial:ℝ)^6) *
      (3*P n*(harmonicR (6*n)-harmonicR n) + 532*n + 63)) (1125*Real.log 10/(4*Real.pi^2)) :=
  harmonic_identity_of_expansion real_expansion

end Sun518
