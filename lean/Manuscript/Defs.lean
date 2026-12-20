import Manuscript.GaussDefs
import Sun518.MomentDefs

/-! # Functions, Euler derivatives and Green's form in the manuscript -/
noncomputable section
namespace Sun518.MS

def v (q : ℝ) := (1 - Real.sqrt (1-q))/2
def G (q : ℝ) := H (v q)
def Z (q : ℝ) := H (1-v q)
def phi (j : ℕ) (q : ℝ) := match j with
  | 0 => G q ^ 2
  | 1 => -2*Real.pi*G q*Z q
  | _ => 2*Real.pi^2*Z q^2
def delta (q : ℝ) := Z q^2 - G q^2
def X (t q : ℝ) := phi 2 q/(2*Real.pi^2) + 2*t*phi 1 q + 8*Real.pi^2*t^2*phi 0 q
def Y (t q : ℝ) := phi 0 q + 2*t*phi 1 q + 4*t^2*phi 2 q

def theta (f : ℝ → ℝ) (q : ℝ) := q * deriv f q
def jet (f : ℝ → ℝ) (q : ℝ) (i : ℕ) := theta^[i] f q
def op (q : ℝ) (x : ℕ → ℝ) :=
  (1-q)*x 3 - q*(3/2*x 2 + 23/36*x 1 + 5/72*x 0)
def pair (q : ℝ) (x y : ℕ → ℝ) :=
  (1-q)*(x 2*y 0 - x 1*y 1 + x 0*y 2) - q/2*(x 1*y 0 + x 0*y 1) - 5*q/36*x 0*y 0

def Regular (f : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 2 → DifferentiableAt ℝ (theta^[i] f) q
def Hom (f : ℝ → ℝ) (q : ℝ) : Prop := Regular f q ∧ op q (jet f q) = 0
def Second (f : ℝ → ℝ) (q : ℝ) : Prop :=
  DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ (theta f) q ∧
    (1-q)*theta (theta f) q = q/2*theta f q + 5*q/144*f q

end Sun518.MS
