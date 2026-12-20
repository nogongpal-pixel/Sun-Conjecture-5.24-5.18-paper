import Sun518.FinishDefs
import Sun518.FluxDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.FinCases

/-! # Projection onto the first three coefficients using six positive sample points -/
noncomputable section
open Filter Topology Asymptotics
namespace Sun518

def pt (i : Fin 6) : ℝ := (i.val : ℝ) + 1
def wt (j : ℕ) : Fin 6 → ℝ :=
  match j with
  | 0 => ![6, -15, 20, -15, 6, -1]
  | 1 => ![-87/10, 117/4, -127/3, 33, -27/2, 137/60]
  | _ => ![29/6, -461/24, 31, -307/12, 65/6, -15/8]

def proj (c : Fin 6 → ℝ) (f : ℝ → ℝ) (x : ℝ) := ∑ i, c i * f (pt i * x)

theorem pt_pos (i : Fin 6) : 0 < pt i := by unfold pt; positivity
theorem pt_le (i : Fin 6) : pt i ≤ 6 := by
  unfold pt
  have h : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  linarith

theorem wt_pow (j k : ℕ) (hj : j ≤ 2) (hk : k ≤ 5) :
    ∑ i, wt j i * pt i ^ k = if j = k then 1 else 0 := by
  have hj' : j ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
  have hk' : k ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  fin_cases hj' <;> fin_cases hk' <;> norm_num [wt, pt, Fin.sum_univ_succ]
end Sun518
