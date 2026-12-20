import Manuscript.GaussDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary moments for the zero-balanced Gauss continuation -/
noncomputable section
namespace Sun518.MS

def GH (x : ℝ) := H (1-x)
def GI (t : ℝ) := ∫ x in (0:ℝ)..1, x^(t-1)*GH x

end Sun518.MS
