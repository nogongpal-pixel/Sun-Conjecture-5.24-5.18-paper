import Sun524.Gamma
import Sun524.Bound
import Sun524.Termwise
import Sun524.Taylor

/-! # Absolute convergence and the passage from an expansion to the five sums -/

open Filter Topology
namespace Sun524

private theorem gc_translated (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/12) :
    DifferentiableAt ℂ gc ((n:ℂ)+z) :=
  gc_diff _ (by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1, Nat.cast_nonneg (α := ℝ) n])

/-- Holomorphy of the translated series at the origin. -/
theorem analytic_Sc : AnalyticAt ℂ Sc 0 :=
  analytic gc_translated (majorant Bc_shift Bc_cont)

theorem smooth_S : ContDiffAt ℝ 5 S 0 :=
  smooth gc_translated (majorant Bc_shift Bc_cont) gc_real

theorem sum_derivatives (j : ℕ) :
    HasSum (fun n : ℕ => iteratedDeriv j g (n:ℝ)) (iteratedDeriv j S 0) :=
  termwise gc_translated (majorant Bc_shift Bc_cont) gc_real j

theorem absolute_convergence (j : ℕ) :
    Summable (fun n : ℕ => ‖iteratedDeriv j g (n:ℝ)‖) :=
  (sum_derivatives j).summable.norm

theorem summable_g (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Summable (fun n : ℕ => g (n+t)) :=
  let ⟨_, hs, hb⟩ := majorant Bc_shift Bc_cont
  have hz : ‖(t:ℂ)‖ < 1/12 := by simpa only [Complex.norm_real, Real.norm_of_nonneg ht.le] using ht'
  Summable.of_norm_bounded hs (fun n => by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_add, gc_real, Complex.norm_real]
      using hb n t hz)

/-- This implication isolates the evaluation of the expansion from all
questions of convergence or termwise differentiation. -/
theorem of_expansion (he : Expansion) : Conjecture524 :=
  let ⟨h1,h2,h3,h4,h5⟩ := derivatives smooth_S he
  ⟨h1 ▸ sum_derivatives 1, h2 ▸ sum_derivatives 2, h3 ▸ sum_derivatives 3,
    h4 ▸ sum_derivatives 4, h5 ▸ sum_derivatives 5⟩

end Sun524
