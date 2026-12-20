import Sun518.KernelDefs

/-! # Finite triangles for the shifted pairing -/

noncomputable section
namespace Sun518

def cell (t h : ℝ) (m n : ℕ) : ℝ :=
  w t (r h) m * w t (p h) n * R h (m+t) (n+t)

def diag (t h : ℝ) (m : ℕ) : ℝ :=
  w t (r h) m * w t (p h) m * kDiag h (m+t)

def tri (t h : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, ((∑ n ∈ Finset.range (m+1), cell t h m n) + diag t h m)

end Sun518
