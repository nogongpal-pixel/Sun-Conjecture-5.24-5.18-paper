import Sun518.Beta

/-! # The Mellin transform and its periodic normalization -/

noncomputable section
open Real Filter Topology Set intervalIntegral
namespace Sun518.MS

def I (D : ℝ → ℝ) (t : ℝ) := ∫ q in (0:ℝ)..1, q^(t-1)*D q

def normFactor (t : ℝ) := t^3 * a t

/-- The recurrence makes the normalized Mellin transform invariant under integer shifts. -/
theorem mellin_periodic (D : ℝ → ℝ)
    (hrec : ∀ t : ℝ, 0 < t → t^3 * I D t = A t * I D (t+1))
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    normFactor (n+t) * I D (n+t) = normFactor t * I D t := by
  induction n
  · simp
  rename_i n ih
  rw [← ih, Nat.cast_succ, add_right_comm (n:ℝ) 1 t, normFactor, normFactor,
    a_recurrence _ (by positivity), mul_right_comm, ← hrec _ (by positivity), mul_right_comm]

theorem a_limit_zero : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h : DifferentiableAt ℝ a 0 := by
    unfold a
    fun_prop (disch := first | exact Or.inl (by norm_num) | positivity |
      (intro n; simp; linarith [Nat.cast_nonneg (α := ℝ) n]))
  simpa [a] using h.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto

end Sun518.MS
