import Sun518.TriDefs

/-! # The energy of the infinite triangle and the radial series in Section 4 -/
noncomputable section
namespace Sun518.MS

def energyRow (t h : ℝ) (m : ℕ) :=
  (∑ n ∈ Finset.range (m+1), cell t h m n) + diag t h m

def energy (t h : ℝ) := ∑' m, energyRow t h m

def radialTerm (t h : ℝ) (m : ℕ) :=
  b t m ^ 2 * (r h * p h)^((m:ℝ) + t) * Q (m+t)
def radial (t h : ℝ) := ∑' m, radialTerm t h m

end Sun518.MS
