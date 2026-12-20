import Sun518.KernelDefs

/-! # Truncated rectangular pairing for two independent shifts -/

noncomputable section
namespace Sun518

def box (s t h : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    w s (r h) m * w t (p h) n * R h (m+s) (n+t)

end Sun518
