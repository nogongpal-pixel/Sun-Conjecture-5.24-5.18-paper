import Sun518.KernelDefs
import Sun518.Geometry

/-! # Polynomial differential certificates for the triangular sum

We differentiate the regular rational formulas directly on the entire ray,
including the turning point `h = 512`. -/

noncomputable section
namespace Sun518

theorem R64 (x y : ℝ) :
    R 64 x y = (196*(x^2 + x*y + y^2) + 15*(x+y) - 3) / 125 := by
  rw [R, M64, Rnum]
  ring

theorem k64 (x : ℝ) : kDiag 64 x = -(1/2) * R 64 x x := by
  rw [R64, kDiag, M64, kNum]
  ring

private theorem M_inv (h : ℝ) (hh : 64 ≤ h) :
    (M h)⁻¹ = M h * (h+16)/(h+256) := by
  have hp : 0 < h := by linarith
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, ← mul_assoc, ← sq, M_sq h hh]
  field_simp

private theorem deriv_quot {h : ℝ} (hh : 64 ≤ h)
    {f d : ℝ → ℝ} {n l : ℝ}
    (hf : HasDerivAt f n h) (hd : HasDerivAt d (l * d h) h) (hne : d h ≠ 0) :
    HasDerivAt (fun s => M s * f s / d s) (M h / d h * (n + (mu h - l) * f h)) h := by
  refine (((M_deriv h hh).fun_mul hf).fun_div hd hne).congr_deriv ?_
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- The correction on the diagonal. -/
theorem k_deriv (h x : ℝ) (hh : 64 ≤ h) :
    HasDerivAt (fun s => kDiag s x)
      (-(Up h/375)*Q x - x*(lr h+lp h)*kDiag h x - 4*lr h/M h*x^3 + M h*lp h*p h*A x) h := by
  have hp : 0 < h := by linarith
  have d := hasDerivAt_id' h
  have dv := ((((d.fun_pow 3).const_mul 5).fun_add
    ((d.fun_pow 2).const_mul 1736)).fun_add (d.const_mul 956416)).add_const 2621440
  have dn := ((((dv.const_mul (-8)).mul_const (x^2)).fun_add
    (((d.const_mul 288).fun_mul ((d.const_mul 43).sub_const 4352)).mul_const x)).fun_add
    ((d.const_mul 144).fun_mul ((d.const_mul 13).sub_const 512)))
  have dd : HasDerivAt (fun s => 15 * (s+256)^3)
      (3/(h+256) * (15 * (h+256)^3)) h := by
    refine (((d.add_const 256).fun_pow 3).const_mul 15).congr_deriv ?_
    field_simp
    ring
  refine (deriv_quot hh dn (l := 3/(h+256)) dd (by dsimp; positivity)).congr_deriv ?_
  rw [Up, ← div_div (200*_), ← div_div (200*_), div_eq_mul_inv _ (M h),
    div_eq_mul_inv _ (M h), M_inv h hh]
  unfold kDiag kNum mu lr lp Q P A p
  norm_num
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- Differential identity for the regular pairing, valid also at `h = 512`. -/
theorem R_deriv (h x y : ℝ) (hh : 64 ≤ h) :
    HasDerivAt (fun s => R s x y)
      (4*lr h/M h*(x^3-r h*A x) + M h*lp h*(y^3-p h*A y) - (x*lr h+y*lp h)*R h x y) h := by
  have hp : 0 < h := by linarith
  have d := hasDerivAt_id' h
  have dm := d.sub_const 8
  have dt := d.sub_const 512
  have da := d.add_const 16
  have db := d.add_const 256
  have dc := d.add_const 64
  have dxx := ((((dm.fun_pow 2).const_mul 4).fun_mul dc).fun_mul
    (db.fun_pow 2)).mul_const (x^2)
  have dxy := (((((dt.const_mul 2).fun_mul dm).fun_mul dc).fun_mul da).fun_mul
    db).mul_const (x*y)
  have dyy := (((dt.fun_pow 2).fun_mul dc).fun_mul (da.fun_pow 2)).mul_const (y^2)
  have dx := (((d.const_mul 48).fun_mul ((((d.fun_pow 2).const_mul 5).fun_add
    (d.const_mul 208)).sub_const 20992)).fun_mul db).mul_const x
  have dy := (((d.const_mul 24).fun_mul ((((d.fun_pow 2).const_mul 41).fun_sub
    (d.const_mul 1664)).sub_const 163840)).fun_mul da).mul_const y
  have d0 := ((d.const_mul 120).fun_mul dc).fun_mul
    (((d.fun_pow 2).fun_sub (d.const_mul 88)).add_const 4096)
  have dn := ((((dxx.fun_sub dxy).fun_add dyy).fun_add dx).fun_sub dy).fun_sub d0
  have dd : HasDerivAt (fun s => (s+16)^2 * (s+256)^3)
      ((2/(h+16) + 3/(h+256)) * ((h+16)^2 * (h+256)^3)) h := by
    refine ((da.fun_pow 2).fun_mul (db.fun_pow 3)).congr_deriv ?_
    field_simp
    ring
  refine (deriv_quot hh dn (l := 2/(h+16) + 3/(h+256)) dd (by dsimp; positivity)).congr_deriv ?_
  rw [div_eq_mul_inv _ (M h), M_inv h hh]
  unfold R Rnum mu lr lp A r p
  norm_num
  field_simp
  ring

end Sun518
