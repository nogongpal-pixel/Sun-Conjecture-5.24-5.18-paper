import Manuscript.PairLimit
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Reconstruction of arbitrary two-jets

The inverse pairing matrix gives the coordinates in the homogeneous basis.
-/

noncomputable section
open Filter Topology Real Matrix
namespace Sun518.MS

private def basisRows (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => jet (phi i) q j

private def dualCols (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (-1:ℝ)^(j:ℕ) *
    pair q (fun n => if n = (i:ℕ) then 1 else 0) (jet (phi (2-j)) q)

private theorem dual_apply (q : ℝ) (x : ℕ → ℝ) (j : Fin 3) :
    ((fun i : Fin 3 => x i) ᵥ* dualCols q) j =
      (-1:ℝ)^(j:ℕ) * pair q x (jet (phi (2-j)) q) := by
  norm_num [vecMul, dotProduct, dualCols, pair, Fin.sum_univ_succ]
  ring

private theorem rows_dual {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    basisRows q * dualCols q = 1 := by
  ext i j
  change ((fun k : Fin 3 => jet (phi i) q k) ᵥ* dualCols q) j = _
  rw [dual_apply, pair_phi hq hq' _ _ (by omega) (by omega), Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos (by omega), if_pos rfl, ← mul_pow]
    norm_num
  rw [if_neg (by omega), if_neg hij, mul_zero]

/-- Coefficients in the homogeneous basis are obtained by pairing with
the reversed, signed basis. Only the first three components are used. -/
theorem reconstruct {b : ℝ} (hb : 0 < b) (hb' : b < 1) (x : ℕ → ℝ) (k : ℕ) (hk : k ≤ 2) :
    x k = ∑ j ∈ Finset.range 3, (-1:ℝ)^j * pair b x (jet (phi (2-j)) b) * jet (phi j) b k := by
  have h := vecMul_vecMul (fun i : Fin 3 => x i) (dualCols b) (basisRows b)
  rw [Matrix.mul_eq_one_comm.mp (rows_dual hb hb'), vecMul_one] at h
  have e := congrFun h.symm (⟨k, by omega⟩ : Fin 3)
  rw [Finset.sum_range]
  convert e using 1
  conv_rhs => rw [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dual_apply]
  rfl

end Sun518.MS
