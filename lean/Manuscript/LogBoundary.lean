import Manuscript.LogPhi

/-! # Section 6, linearization of the boundary value

Each of the three coefficient errors is cubic. Their squares contribute
at order six, leaving precisely the integral of the first branch.
-/

noncomputable section
open Real Filter Topology Asymptotics
namespace Sun518.MS

theorem boundary_expansion
    (hv : ∀ t : ℝ, 0 < t → edge t t / 2 =
      abg t u 0 ^ 2/(4*π^2) - abg t u 1 ^ 2 + 4*π^2*abg t u 2 ^ 2) :
    (fun t => edge t t / 2 - (-(1/(4*π^2) - t^2 + 4*π^2*t^4) +
      t^3 * (∫ q in (0:ℝ)..u, density t q * X t q)))
      =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
  have hu : 0 < u := by norm_num [u]
  have hu' : u ≤ 1 := by norm_num [u]
  have h (j : ℕ) (hj : j ≤ 2) := ((abg_expansion hu hu' j hj).pow 2).congr_right
    (g₂ := fun t => t^6) (fun t => by ring)
  have h₀ := (h 0 (by decide)).const_mul_left (1/(4*π^2))
  have h₂ := (h 2 (by decide)).const_mul_left (4*π^2)
  refine ((h₀.sub (h 1 (by decide))).add h₂).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hv t ht, X_integral hu hu' ht]
  ring

end Sun518.MS
