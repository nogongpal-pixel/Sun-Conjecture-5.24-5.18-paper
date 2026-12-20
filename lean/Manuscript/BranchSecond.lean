import Manuscript.BranchSubstitution
import Manuscript.Gauss

/-! # The two solutions of the transformed second-order equation -/

open Set Real
namespace Sun518.MS

theorem G_second (q : ℝ) (hq : 0 < q) (hq' : q < 1) : Second G q :=
  first_second_of_ode H_analytic H_ode q hq hq'

theorem Z_second (q : ℝ) (hq : 0 < q) (hq' : q < 1) : Second Z q :=
  second_second_of_ode H_analytic H_ode q hq hq'

theorem G_pos (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : 0 < G q :=
  H_pos _ (v_pos q hq hq') (v_range q hq hq').2

theorem Z_pos (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : 0 < Z q :=
  H_pos _ (sub_pos.mpr (v_range q hq hq').2) (by linarith [v_pos q hq hq'])

theorem G_analytic (q : ℝ) (hq : 0 < q) (hq' : q < 1) : AnalyticAt ℝ G q := by
  have hv := v_range q hq hq'.le
  exact (H_analytic (v q) (by rw [abs_of_pos hv.1]; exact hv.2)).comp (v_analytic_at q hq')

theorem Z_analytic (q : ℝ) (hq : 0 < q) (hq' : q < 1) : AnalyticAt ℝ Z q := by
  have hv := v_range q hq hq'.le
  have he : |1-v q| < 1 := by rw [abs_of_pos (sub_pos.mpr hv.2)]; linarith [hv.1]
  have hv₁ : AnalyticAt ℝ (fun z => 1-v z) q := analyticAt_const.sub (v_analytic_at q hq')
  exact (H_analytic _ he).comp (f := fun z => 1-v z) hv₁

end Sun518.MS
