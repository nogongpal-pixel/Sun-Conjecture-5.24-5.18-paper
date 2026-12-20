import Sun524

/-! # Statement and dependency audit
This restatement uses only Mathlib terms in its type. In particular no
project-specific proposition or hypothesis occurs in the statement.
Run with `lake env lean Audit.lean` after `lake build`.
-/

theorem checked_statement :
    let g : ℝ → ℝ := fun x =>
      (92*x^3 + 54*x^2 + 12*x + 1) / (6*x + 1) *
        (Real.Gamma (2*x+1)^8 * Real.Gamma (3*x+1) /
          ((256:ℝ)^x * Real.Gamma (x+1)^13 * Real.Gamma (6*x+1)))
    HasSum (fun n : ℕ => iteratedDeriv 1 g (n:ℝ)) 0 ∧
    HasSum (fun n : ℕ => iteratedDeriv 2 g (n:ℝ)) (-12) ∧
    HasSum (fun n : ℕ => iteratedDeriv 3 g (n:ℝ)) 0 ∧
    HasSum (fun n : ℕ => iteratedDeriv 4 g (n:ℝ)) (192 * Real.pi^2) ∧
    HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-30240 * (riemannZeta 3).re) :=
  let ⟨h₁,h₂,h₃,h₄,_⟩ := Sun524.sun_conjecture_5_24
  ⟨h₁,h₂,h₃,h₄,Sun524.fifth_sum⟩

#print axioms checked_statement
#print axioms Sun524.sun_conjecture_5_24
#print axioms Sun524.main_expansion
#print axioms Sun524.absolute_convergence
#print axioms Sun524.sum_derivatives
#print axioms Sun524.zeta3_eq
#print axioms Sun524.row_limit
#print axioms Sun524.initial_correction
#print axioms Sun524.bilateral_evaluation
#print axioms Sun524.legendre_identity
