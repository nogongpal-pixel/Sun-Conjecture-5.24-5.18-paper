import Sun518.Geometry
import Sun518.TriDefs
import Sun518.BoxDefs

/-! # Vanishing of the finite triangular sums at infinity

Scale the two rational kernels by the degree of their denominators. Their
limits at infinity can then be computed by substituting zero for `1/h`.
-/

noncomputable section
open Filter Topology
namespace Sun518

theorem R_top (x y : ℝ) :
    Tendsto (fun h => R h x y) atTop (𝓝 (4*x^2 - 2*(x*y) + y^2)) := by
  let f : ℝ → ℝ := fun z =>
      4 * (1-8*z)^2 * (1+64*z) * (1+256*z)^2 * x^2
    - 2 * (1-512*z) * (1-8*z) * (1+64*z) * (1+16*z) * (1+256*z) * (x*y)
    + (1-512*z)^2 * (1+64*z) * (1+16*z)^2 * y^2
    + 48 * z * (5 + 208*z - 20992*z^2) * (1+256*z) * x
    - 24 * z * (41 - 1664*z - 163840*z^2) * (1+16*z) * y
    - 120 * z * (1+64*z) * (1 - 88*z + 4096*z^2)
  let d : ℝ → ℝ := fun z => (1+16*z)^2 * (1+256*z)^3
  have hn := ((show Continuous f by unfold f; fun_prop).tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hd := ((show Continuous d by unfold d; fun_prop).tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hl := (tendsto_M.mul hn).div hd (by norm_num [d])
  rw [show f 0 = 4*x^2 - 2*(x*y) + y^2 by simp [f], show d 0 = 1 by norm_num [d],
    one_mul, div_one] at hl
  refine hl.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  have h₁ : f h⁻¹ = Rnum h x y / h^5 := by
    unfold f Rnum
    field_simp
  have h₂ : d h⁻¹ = ((h+16)^2 * (h+256)^3) / h^5 := by
    unfold d
    field_simp
  simp only [Function.comp_apply, Pi.div_apply, h₁, h₂, R]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (by positivity)]

theorem kDiag_top (x : ℝ) :
    Tendsto (fun h => kDiag h x) atTop (𝓝 (-8*x^2/3)) := by
  let f : ℝ → ℝ := fun z =>
      -8 * (5 + 1736*z + 956416*z^2 + 2621440*z^3) * x^2
    + 288 * z * (43 - 4352*z) * x + 144 * z * (13 - 512*z)
  let d : ℝ → ℝ := fun z => 15 * (1+256*z)^3
  have hn := ((show Continuous f by unfold f; fun_prop).tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hd := ((show Continuous d by unfold d; fun_prop).tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hl := (tendsto_M.mul hn).div hd (by norm_num [d])
  rw [show 1 * f 0 / d 0 = -8*x^2/3 by unfold f d; ring] at hl
  refine hl.congr' ((eventually_gt_atTop 0).mono ?_)
  intro h hh
  have h₁ : f h⁻¹ = kNum h x / h^3 := by
    unfold f kNum
    field_simp
  have h₂ : d h⁻¹ = (15 * (h+256)^3) / h^3 := by
    unfold d
    field_simp
  simp only [Function.comp_apply, Pi.div_apply, h₁, h₂, kDiag]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (by positivity)]

theorem w_r_top (s : ℝ) (hs : 0 < s) (m : ℕ) :
    Tendsto (fun h => w s (r h) m) atTop (𝓝 0) := by
  have h := (tendsto_r.rpow_const (Or.inr (by positivity : 0 ≤ (m:ℝ)+s))).const_mul (b s m)
  rw [Real.zero_rpow (by positivity), mul_zero] at h
  exact h

theorem cell_top (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (m n : ℕ) :
    Tendsto (fun h => w s (r h) m * w t (p h) n * R h (m+s) (n+t)) atTop (𝓝 0) := by
  have hp := (tendsto_p.rpow_const (Or.inr (by positivity : 0 ≤ (n:ℝ)+t))).const_mul (b t n)
  have hl := ((w_r_top s hs m).mul hp).mul (R_top (m+s) (n+t))
  rw [zero_mul, zero_mul] at hl
  exact hl

theorem diag_top (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Tendsto (fun h => diag t h m) atTop (𝓝 0) := by
  have hp := (tendsto_p.rpow_const (Or.inr (by positivity : 0 ≤ (m:ℝ)+t))).const_mul (b t m)
  have hl := ((w_r_top t ht m).mul hp).mul (kDiag_top (m+t))
  rw [zero_mul, zero_mul] at hl
  exact hl

theorem tri_top (t : ℝ) (ht : 0 < t) (N : ℕ) :
    Tendsto (fun h => tri t h N) atTop (𝓝 0) := by
  have hrow (m : ℕ) : Tendsto (fun h => ∑ n ∈ Finset.range (m+1), cell t h m n)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (f := fun n h => cell t h m n) (a := fun _ => 0)
        (Finset.range (m+1)) (fun n _ => cell_top t t ht ht.le m n)
  simpa only [tri, add_zero, Finset.sum_const_zero] using
    tendsto_finset_sum (f := fun m h => (∑ n ∈ Finset.range (m+1), cell t h m n) + diag t h m)
      (a := fun _ => 0+0) (Finset.range N) (fun m _ => (hrow m).add (diag_top t ht m))

theorem tendsto_box_atTop (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (N : ℕ) :
    Tendsto (fun h => box s t h N) atTop (𝓝 0) := by
  have hsum {f : ℕ → ℝ → ℝ} (hf : ∀ n, Tendsto (f n) atTop (𝓝 0)) :
      Tendsto (fun h => ∑ n ∈ Finset.range N, f n h) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (f := f) (a := fun _ => 0) (Finset.range N) (fun n _ => hf n)
  unfold box
  exact hsum (fun m => hsum (fun n => cell_top s t hs ht m n))

end Sun518
