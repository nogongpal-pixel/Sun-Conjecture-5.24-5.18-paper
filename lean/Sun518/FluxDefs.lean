import Sun518.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Filter
namespace Sun518

def mesh : Filter (ℕ × ℝ) := atTop.curry atTop
def fN (t q : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, w t q n
def base (s t h : ℝ) := Real.exp (-(2*s+t)*Real.log (h-63))/(h-63)
def fi (s t h : ℝ) (N : ℕ) :=
  Real.exp (t*L (p h)) * lp h * M h * fN s (r h) N + base s t h
def fc (s t h : ℝ) (N : ℕ) :=
  4*lr h/M h * Real.exp (s*L (r h)) * fN t (p h) N + 8 * base s t h
def IX (s t : ℝ) (z : ℕ × ℝ) := ∫ h in (64:ℝ)..z.2, fi s t h z.1
def CX (s t : ℝ) (z : ℕ × ℝ) := ∫ h in (64:ℝ)..z.2, fc s t h z.1

def errR (s t h : ℝ) (N : ℕ) :=
  4*lr h/M h * ((N:ℝ)+s)^3 * w s (r h) N * fN t (p h) N
def errP (s t h : ℝ) (N : ℕ) :=
  lp h*M h*fN s (r h) N *
    (J t * ((N:ℝ)+t)^3 * w t (p h) N - (N:ℝ)^3 * w 0 (p h) N)
end Sun518
