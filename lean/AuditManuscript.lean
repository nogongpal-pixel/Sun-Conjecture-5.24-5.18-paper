import Manuscript

/-! # Closed statements, using only Mathlib notation in the types

Run `lake env lean AuditManuscript.lean` after `lake build Manuscript`.
-/

open Filter Topology Asymptotics

theorem checked_statement_518 :
    let g : ℝ → ℝ := fun x =>
      (532*x^2 + 126*x + 9) * (Real.Gamma (6*x+1) / (10^(6*x) * Real.Gamma (x+1)^6))
    HasSum (fun n : ℕ => iteratedDeriv 1 g (n:ℝ)) 0 ∧
    HasSum (fun n : ℕ => iteratedDeriv 2 g (n:ℝ)) (-250) ∧
    HasSum (fun n : ℕ => iteratedDeriv 3 g (n:ℝ)) 0 ∧
    HasSum (fun n : ℕ => iteratedDeriv 4 g (n:ℝ)) (15000 * Real.pi^2) ∧
    HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-6510000 * (riemannZeta 3).re) :=
  let ⟨h₁,h₂,h₃,h₄,_⟩ := Sun518.MS.sun_conjecture_5_18
  ⟨h₁,h₂,h₃,h₄,Sun518.MS.fifth_sum⟩

theorem checked_expansion_518 :
    let g : ℂ → ℂ := fun x =>
      (532*x^2 + 126*x + 9) * (Complex.Gamma (6*x+1) / (10^(6*x) * Complex.Gamma (x+1)^6))
    let S : ℂ → ℂ := fun t => ∑' n : ℕ, g ((n:ℂ)+t)
    AnalyticAt ℂ S 0 ∧
      (fun z => S z - (375/(4*(Real.pi : ℂ)^2) - 125*z^2 +
        625*(Real.pi : ℂ)^2*z^4 - 54250*riemannZeta 3*z^5)) =O[𝓝 (0:ℂ)] (fun z => z^6) := by
  rw [← Sun518.MS.zeta3_eq]
  exact Sun518.MS.main_expansion

theorem checked_harmonic_518 :
    let H : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)
    HasSum (fun n : ℕ => ((6*n).factorial:ℝ) / (10^(6*n) * (n.factorial:ℝ)^6) *
      (3*(532*(n:ℝ)^2 + 126*n + 9)*(H (6*n)-H n) + 532*n + 63)) (1125*Real.log 10/(4*Real.pi^2)) :=
  Sun518.MS.harmonic_identity

#print axioms checked_statement_518
#print axioms checked_expansion_518
#print axioms checked_harmonic_518
#print axioms Sun518.MS.sun_conjecture_5_18
#print axioms Sun518.absolute_convergence
#print axioms Sun518.sum_derivatives
#print axioms Sun518.MS.reduction
#print axioms Sun518.MS.triangle_identity
#print axioms Sun518.MS.phi_upper_open
#print axioms Sun518.MS.fixed_local
#print axioms Sun518.MS.uniform_second
#print axioms Sun518.MS.mellin
