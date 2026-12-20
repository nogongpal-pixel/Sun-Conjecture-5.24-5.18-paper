import Sun524.Analytic
import Sun524.Pair
import Sun524.PochLimit
import Sun524.Reflection
import Sun524.Reduction
import Sun524.Tails

/-! # The transformation of the translated series
The boundary as k → ∞ is evaluated here. The different limit x → ∞
of the *sum* of a row is isolated as the hypothesis `RowLimit`.
-/
open Filter Topology
namespace Sun524

/-- The limiting row lemma of Section 3 of the manuscript. -/
def RowLimit : Prop := Tendsto T atTop (𝓝 (1 / (8 * Real.pi^2)))

theorem weight_limit (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (fun k : ℕ => (k:ℝ)^4 * B (n+t) * W (n+t) k) atTop
      (𝓝 ((2*((n:ℝ)+t)-1)^2/16 * C (n+t))) :=
  have hne := avoid_halves n t ht ht'
  have hx : 0 < (n:ℝ)+t := by positivity
  by simpa only [reflect_constant (n+t) hx hne] using poch_limit (n+t) hx hne

theorem row_summable (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Summable (F (n+t)) :=
  summable_F_of_limit _ _ (weight_limit n t ht ht')

theorem G_boundary (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (G (n+t)) atTop
      (𝓝 (C (n+t+1)*N (n+t+1) - C (n+t)*N (n+t) - C (n+t)*p (n+t)/64)) :=
  G_limit _ (by positivity) (lattice n 0 t ht ht').1 (weight_limit n t ht ht')

theorem row_step (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    g (n+t)/48 - C (n+t)*p (n+t)/64 = R (n+t+1) - R (n+t) :=
  row_difference (n+t) (row_summable n t ht ht')
    (by simpa only [Nat.cast_add, Nat.cast_one, add_right_comm (n:ℝ) 1 t] using
      row_summable (n+1) t ht ht')
    (fun k => WZ n k t ht ht')
    (G_zero _ (by positivity) (lattice n 0 t ht ht').1)
    (G_boundary n t ht ht')

theorem transform_at (htop : RowLimit) (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    S t = 6/Real.pi^2 + 3/4*Real.cos (Real.pi*t)*U t + E t :=
  let ⟨hb,hc,hu⟩ := tails B_shift (fun x hx => A_shift x hx.le) t ht
  reduction t (summable_g t ht ht') hu hb hc
    (Tendsto.comp (show Tendsto T atTop _ from htop)
      (tendsto_atTop_add_const_right atTop t tendsto_natCast_atTop_atTop))
    (fun n => row_step n t ht ht')

theorem transformation (htop : RowLimit) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S t = 6/Real.pi^2 + 3/4*Real.cos (Real.pi*t)*U t + E t :=
  (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1/12 by norm_num))).mono
    (fun t h => transform_at htop t h.1 h.2)

end Sun524
