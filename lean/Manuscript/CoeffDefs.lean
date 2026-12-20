import Manuscript.Cauchy
import Manuscript.EulerUniform

/-! # Taylor coefficients of the Euler derivatives at zero shift -/
noncomputable section
namespace Sun518.MS

def tc (j k : ℕ) (q : ℝ) := realCoeff (fun z => thetaC^[k] (Fc z) q) (1/10) j

end Sun518.MS
