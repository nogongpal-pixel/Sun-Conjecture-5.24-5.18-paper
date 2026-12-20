import Sun518.MomentDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Changing frames in the two pairings

In ordinary coordinates `edgeForm` comes from `selfForm` by a triangular
transformation of determinant `-8`. The first four entries of the Gram
matrix of `selfForm` already fix its determinant. Thus we can determine
the normalization of `edgeForm` without computing the other two entries
of the first pairing.
-/

noncomputable section

namespace Sun518

open Matrix

private def dualRow (x : ℕ → ℝ) : Fin 3 → ℝ :=
  ![(1-u)*x 2 - u/2*x 1 - 5*u/36*x 0, -(1-u)*x 1 - u/2*x 0, (1-u)*x 0]

private def coordinates (x : ℕ → ℝ) : Fin 3 → ℝ := ![x 0,x 1,x 2]

private def columns (x y z : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => coordinates (![x,y,z] j) i

private def rows (x y z : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![dualRow z, -dualRow y, dualRow x]

private def transform : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2,0,0; -3/7,-2,0; -9/686,-6/49,2]

private theorem gram_entries (T : Matrix (Fin 3) (Fin 3) ℝ)
    (F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (hs : ∀ a b, F a b = F b a)
    (h : ∀ a b, (dualRow a ᵥ* T) ⬝ᵥ coordinates b = F a b) (x y z : ℕ → ℝ) :
    rows x y z * T * columns x y z =
      !![F x z, F y z, F z z; -F x y, -F y y, -F y z; F x x, F x y, F x z] := by
  have hn (a b : ℕ → ℝ) : ((-dualRow a) ᵥ* T) ⬝ᵥ coordinates b = -F a b := by
    rw [neg_vecMul, neg_dotProduct, h]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (h z x).trans (hs z x)
  · exact (h z y).trans (hs z y)
  · exact h z z
  · exact (hn y x).trans (congrArg Neg.neg (hs y x))
  · exact hn y y
  · exact hn y z
  · exact h x x
  · exact h x y
  · exact h x z

private theorem det_three (a b c d e f g h i : ℝ) :
    Matrix.det !![a,b,c; d,e,f; g,h,i] =
      a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g :=
  det_fin_three _

/-- The determinant of the edge pairing in a partially normalized frame. -/
theorem frame_det (x y z : ℕ → ℝ)
    (h00 : selfForm x x = 0) (h01 : selfForm x y = 0) (h02 : selfForm x z = 1)
    (h11 : selfForm y y = -1) (e01 : edgeForm x y = 0) (e11 : edgeForm y y = -2)
    (e12 : edgeForm y z = 0) :
    edgeForm x x * edgeForm z z - edgeForm x z ^ 2 = 4 := by
  have ht : transform.det = -8 := by norm_num [transform, det_three]
  have h : (rows x y z * transform * columns x y z).det =
      -8 * (rows x y z * columns x y z).det := by
    simp only [det_mul, ht]
    ring
  have hB := gram_entries 1 selfForm (by intros; unfold selfForm; ring) (by
    intros
    rw [vecMul_one]
    norm_num [dualRow, coordinates, selfForm, dotProduct, Fin.sum_univ_succ]
    ring) x y z
  rw [Matrix.mul_one] at hB
  have hE := gram_entries transform edgeForm (by intros; unfold edgeForm; ring) (by
    intros
    norm_num [dualRow, coordinates, transform, edgeForm, vecMul, dotProduct,
      Fin.sum_univ_succ, u]
    ring) x y z
  rw [hE, hB, h00, h01, h02, h11, e01, e11, e12] at h
  norm_num [det_three] at h
  linarith

/-- The two remaining entries are affine expressions in the first entry.
In the determinant their quadratic contributions cancel. -/
theorem frame_value (x y z : ℕ → ℝ)
    (h00 : selfForm x x = 0) (h01 : selfForm x y = 0) (h02 : selfForm x z = 1)
    (h11 : selfForm y y = -1) (e01 : edgeForm x y = 0) (e11 : edgeForm y y = -2)
    (e12 : edgeForm y z = 0)
    (e02 : edgeForm x z = 1 - 2*Real.pi^2 * edgeForm x x)
    (e22 : edgeForm z z = -2*Real.pi^2 * (edgeForm x z - 4)) :
    edgeForm x x = 1/(2*Real.pi^2) := by
  have h := frame_det x y z h00 h01 h02 h11 e01 e11 e12
  rw [e22, e02] at h
  apply (eq_div_iff (by positivity : 2*Real.pi^2 ≠ 0)).mpr
  linarith

end Sun518
