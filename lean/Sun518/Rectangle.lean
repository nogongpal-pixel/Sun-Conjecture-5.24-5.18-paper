import Sun518.Triangle
import Sun518.BoxDefs
import Sun518.Coeff

/-! # Rectangular summation and the common endpoint

The finite boundary at `h = 64` is a polynomial in the first three
truncated moments. We pass to the limit using their absolute convergence.
-/

noncomputable section
open Finset
namespace Sun518

/-- The two finite differences telescope independently in the two directions. -/
theorem box_deriv {s t h : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hh : 64 ≤ h) (N : ℕ) :
    HasDerivAt (fun z => box s t z N)
      (4*lr h/M h * (s^3 * Real.exp (s*L (r h)) - ((N:ℝ)+s)^3 * w s (r h) N) *
          (∑ n ∈ range N, w t (p h) n)
        + lp h * M h * (t^3 * Real.exp (t*L (p h)) - ((N:ℝ)+t)^3 * w t (p h) N) *
          (∑ m ∈ range N, w s (r h) m)) h := by
  refine (HasDerivAt.fun_sum (u := range N) (fun m _ =>
    HasDerivAt.fun_sum (u := range N) (fun n _ => cell_deriv hs.le ht hh m n))).congr_deriv ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_range_sub']
  simp only [flux, Nat.cast_zero, zero_add, w_zero s _ hs.le (r_pos h hh), w_zero t _ ht (p_pos h hh)]
  rw [mul_comm (M h) (lp h), mul_right_comm (lp h * M h)]

open Filter Topology

private def momN (t : ℝ) (N j : ℕ) : ℝ :=
  ∑ n ∈ range N, w t u n * ((n:ℝ)+t)^j

private theorem box_64 (s t : ℝ) (N : ℕ) :
    box s t 64 N = edgeForm (momN s N) (momN t N) := by
  simp only [box, r64, p64, edgeForm, mul_assoc (3:ℝ), momN, sum_mul]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [R64]
  ring

private theorem tendsto_momN (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (momN t) atTop (𝓝 (mom t)) :=
  tendsto_pi_nhds.mpr fun j => (summable_mom t ht j).hasSum.tendsto_sum_nat

theorem tendsto_box_64 (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) :
    Tendsto (box s t 64) atTop (𝓝 (edge s t)) := by
  have hc : Continuous (fun xy : (ℕ → ℝ) × (ℕ → ℝ) => edgeForm xy.1 xy.2) := by
    unfold edgeForm
    fun_prop
  rw [funext (box_64 s t)]
  have hx := (hc.tendsto (mom s, mom t)).comp
    ((tendsto_momN s hs.le).prodMk_nhds (tendsto_momN t ht))
  simpa only [Function.comp_def, edge] using hx

theorem tendsto_tri_64 (t : ℝ) (ht : 0 < t) :
    Tendsto (tri t 64) atTop (𝓝 (edge t t / 2)) := by
  refine ((tendsto_box_64 t t ht ht.le).div_const 2).congr'
    (Eventually.of_forall fun N => ?_)
  rw [tri_64, box, r64, p64, one_div, div_eq_inv_mul]

end Sun518
