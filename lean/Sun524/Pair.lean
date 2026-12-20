import Sun524.Gamma
import Sun524.Shifts
import Sun524.Rational
import Sun524.Upper
import Mathlib.Analysis.PSeries

/-! # The WZ equation on its translated lattice and the two boundaries -/
noncomputable section
open Filter Topology Asymptotics
namespace Sun524

/-- A fourth-power bound on the Pochhammer product gives a summable cubic tail. -/
theorem summable_F_of_limit (x a : ℝ)
    (hw : Tendsto (fun k : ℕ => (k:ℝ)^4 * B x * W x k) atTop (𝓝 a)) :
    Summable (F x) :=
  have hp : Summable (fun k : ℕ => 1 / (k:ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hi : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := (hw.mul ((hi.const_mul x).const_add 2)).mul_const (H x)
  have hg : (F x) =O[atTop] (fun k : ℕ => 1 / (k:ℝ)^3) :=
    isBigO_of_div_tendsto_nhds
      ((eventually_gt_atTop (0:ℕ)).mono fun k hk h => False.elim ((by positivity : (1:ℝ)/k^3 ≠ 0) h))
      _ (hlim.congr' ((eventually_gt_atTop (0:ℕ)).mono fun k hk => by
        simp only [Pi.div_apply, F]
        field_simp))
  let ⟨c, hc⟩ := isBigO_iff.mp hg
  Summable.of_norm_bounded_eventually (hp.norm.mul_left c) (by simpa only [Nat.cofinite_eq_atTop] using hc)


theorem WZ (n k : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    F (n+t+1) k - F (n+t) k = G (n+t) (k+1) - G (n+t) k :=
  let x := (n:ℝ)+t
  have hx : 0 < x := by unfold x; positivity
  have ha := (lattice n k t ht ht').1
  have hb := (lattice n k t ht ht').2
  have hc : 4*((k:ℝ)+1)-2*x-1 ≠ 0 :=
    by simpa only [Nat.cast_add, Nat.cast_one] using (lattice n (k+1) t ht ht').2
  have he := congrArg (fun y => B x * W x k * y)
    (rational x k hx (by positivity) ha hb hc)
  show F (x+1) k - F x k = G x (k+1) - G x k from
    by
      simp only [F, G, B_shift x (by linarith), W_shift x k hx ha hb, W_succ x k hx,
        Nat.cast_add, Nat.cast_one]
      linarith only [he]

theorem G_zero (x : ℝ) (hx : 0 < x) (ha : 2*x-1 ≠ 0) :
    G x 0 = B (x+1)*M (x+1) - B x*M x - g x/48 := by
  simp only [G, show W x 0 = 1 by simp [W, poch], Nat.cast_zero, lower_rational x hx ha,
    B_shift x (by linarith), g, div_eq_mul_inv, mul_inv]
  ring

theorem avoid_halves (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) (m : ℕ) :
    (n:ℝ)+t ≠ (m:ℝ)+1/2 :=
  match le_or_gt n m with
  | .inl h => by linarith [show (n:ℝ) ≤ m by exact_mod_cast h]
  | .inr h => by linarith [show (m:ℝ)+1 ≤ n by exact_mod_cast Nat.succ_le_of_lt h]

end Sun524
