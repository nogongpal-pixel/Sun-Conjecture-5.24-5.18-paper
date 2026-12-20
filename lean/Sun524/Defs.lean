import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The translated series in Sun's Conjecture 5.24
Real formulas are used for the statement. Their complex extensions are used for
normal convergence. The gamma quotients are used only in their regular domain.
-/
noncomputable section
open Filter Topology Asymptotics

namespace Sun524

def P (x : ℝ) : ℝ := 92*x^3 + 54*x^2 + 12*x + 1

def B (x : ℝ) : ℝ :=
  Real.Gamma (2*x+1)^8 * Real.Gamma (3*x+1) /
    (256^x * Real.Gamma (x+1)^13 * Real.Gamma (6*x+1))

def g (x : ℝ) : ℝ := P x / (6*x+1) * B x

def r (x : ℝ) : ℝ :=
  4*(x+1/2)^8 / ((x+1)^5 * (3*x+1/2) * (3*x+3/2) * (3*x+5/2))

def S (t : ℝ) : ℝ := ∑' n : ℕ, g ((n:ℝ)+t)

def Pc (z : ℂ) : ℂ := 92*z^3 + 54*z^2 + 12*z + 1

def Bc (z : ℂ) : ℂ :=
  Complex.Gamma (2*z+1)^8 * Complex.Gamma (3*z+1) /
    (256^z * Complex.Gamma (z+1)^13 * Complex.Gamma (6*z+1))

def gc (z : ℂ) : ℂ := Pc z / (6*z+1) * Bc z

def rc (z : ℂ) : ℂ :=
  4*(z+1/2)^8 / ((z+1)^5 * (3*z+1/2) * (3*z+3/2) * (3*z+5/2))

def Sc (t : ℂ) : ℂ := ∑' n : ℕ, gc ((n:ℂ)+t)

/-- Apéry's constant, defined by its positive Dirichlet series. -/
def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^3

def mainPoly (t : ℝ) : ℝ :=
  12 / Real.pi ^ 2 - 6*t^2 + 8*Real.pi^2*t^4 - 252*zeta3*t^5

/-- A right-hand asymptotic expansion suffices for identifying the derivatives. -/
def Expansion : Prop :=
  (fun t => S t - mainPoly t) =O[𝓝[>] (0:ℝ)] (fun t => t^6)

/-- The five identities, with convergence included. -/
def Conjecture524 : Prop :=
  HasSum (fun n : ℕ => iteratedDeriv 1 g (n:ℝ)) 0 ∧
  HasSum (fun n : ℕ => iteratedDeriv 2 g (n:ℝ)) (-12) ∧
  HasSum (fun n : ℕ => iteratedDeriv 3 g (n:ℝ)) 0 ∧
  HasSum (fun n : ℕ => iteratedDeriv 4 g (n:ℝ)) (192 * Real.pi^2) ∧
  HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-30240 * zeta3)

end Sun524
