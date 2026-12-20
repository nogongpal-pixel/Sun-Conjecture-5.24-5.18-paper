import Sun524.MDefs

/-! # Normalizing the regularized summand before estimating its derivative -/

noncomputable section
namespace Sun524

/-- Logarithm of the ratio between the summand and its leading term.
It vanishes at `t = -1/2`, independently of the index `m`. -/
def logCorr (m t : ℝ) : ℝ :=
  Real.log (2*m-t-1/2) - Real.log (2*m) +
    4*(Real.log (Real.Gamma (m-t)) - Real.log (Real.Gamma (m+1/2)) +
      (1/2+t)*Real.log m)

def regKernel (m t : ℝ) : ℝ := m^(-1-4*t) * (Real.exp (logCorr m t) - 1)

end Sun524
