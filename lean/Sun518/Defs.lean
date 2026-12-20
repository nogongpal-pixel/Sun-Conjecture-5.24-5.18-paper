import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sun's Conjecture 5.18 and the shifted Almkvist–Guillera series -/
noncomputable section
open Filter Topology Asymptotics
namespace Sun518

def P (x : ℝ) : ℝ := 532*x^2 + 126*x + 9
def B (x : ℝ) : ℝ := Real.Gamma (6*x+1) / (10^(6*x) * Real.Gamma (x+1)^6)
def g (x : ℝ) : ℝ := P x * B x
def S (t : ℝ) : ℝ := ∑' n : ℕ, g ((n:ℝ)+t)

def Pc (x : ℂ) : ℂ := 532*x^2 + 126*x + 9
def Bc (x : ℂ) : ℂ := Complex.Gamma (6*x+1) / (10^(6*x) * Complex.Gamma (x+1)^6)
def gc (x : ℂ) : ℂ := Pc x * Bc x
def Sc (t : ℂ) : ℂ := ∑' n : ℕ, gc ((n:ℂ)+t)

def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^3
def mainPoly (t : ℝ) : ℝ :=
  375 / (4*Real.pi^2) - 125*t^2 + 625*Real.pi^2*t^4 - 54250*zeta3*t^5
def Expansion : Prop :=
  (fun t => S t - mainPoly t) =O[𝓝[>] (0:ℝ)] (fun t => t^6)
def Conjecture518 : Prop :=
  HasSum (fun n : ℕ => iteratedDeriv 1 g (n:ℝ)) 0 ∧
  HasSum (fun n : ℕ => iteratedDeriv 2 g (n:ℝ)) (-250) ∧
  HasSum (fun n : ℕ => iteratedDeriv 3 g (n:ℝ)) 0 ∧
  HasSum (fun n : ℕ => iteratedDeriv 4 g (n:ℝ)) (15000 * Real.pi^2) ∧
  HasSum (fun n : ℕ => iteratedDeriv 5 g (n:ℝ)) (-6510000 * zeta3)

def rho : ℝ := (3/5:ℝ)^6
def a (x : ℝ) : ℝ := Real.Gamma (6*x+1) /
  (1728^x * Real.Gamma (3*x+1) * Real.Gamma (x+1)^3)
def J (t : ℝ) : ℝ := Real.Gamma (6*t+1) / (Real.Gamma (3*t+1) * Real.Gamma (t+1)^3)
def A (x : ℝ) : ℝ := (x+1/6)*(x+1/2)*(x+5/6)
def Q (x : ℝ) : ℝ := (6*x+1)*P x
def b (t : ℝ) (n : ℕ) : ℝ := a (n+t) / J t
def w (t q : ℝ) (n : ℕ) : ℝ := b t n * q^((n:ℝ)+t)
def F (t q : ℝ) : ℝ := ∑' n : ℕ, w t q n
def L (q : ℝ) : ℝ := Real.log (q/1728)
def u : ℝ := 27/125

def r (h : ℝ) : ℝ := 1728*h/(h+16)^3
def p (h : ℝ) : ℝ := 1728*h^2/(h+256)^3
def M (h : ℝ) : ℝ := Real.sqrt ((h+256)/(h+16))
def U (h : ℝ) : ℝ := (h-64)/Real.sqrt ((h+16)*(h+256))
def lr (h : ℝ) : ℝ := -2*(h-8)/(h*(h+16))
def lp (h : ℝ) : ℝ := (512-h)/(h*(h+256))
def mu (h : ℝ) : ℝ := -120/((h+16)*(h+256))
def Up (h : ℝ) : ℝ := 200*(h+64)/(M h*(h+16)^2*(h+256))

end Sun518
