import Manuscript.Defs
import Sun518.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Continuing both Gauss solutions through the turning point -/

noncomputable section
open Filter Topology Set Real
namespace Sun518.MS

theorem sqrt_analytic_at {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun z => √(f z)) x := by
  refine ((hf.log hpos).mul (analyticAt_const (v := (1/2 : ℝ)))).rexp.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
  rw [sqrt_eq_rpow, rpow_def_of_pos hz]
  rfl

/-- An analytic signed choice of the root that vanishes at the turning point. -/
def signedRoot (h : ℝ) : ℝ := (h-512) * √((h+64)/(h+256)^3)

def signedV (h : ℝ) : ℝ := (1-signedRoot h)/2

theorem signedRoot_sq (h : ℝ) (hh : 64 ≤ h) : signedRoot h ^ 2 = 1-p h := by
  have hp : 0 < h := by linarith
  rw [signedRoot, mul_pow, sq_sqrt (by positivity), p]
  field_simp
  ring

theorem signedV_mem (h : ℝ) (hh : 64 ≤ h) : signedV h ∈ Ioo (0:ℝ) 1 := by
  have hl := signedRoot_sq h hh
  have hp := p_pos h hh
  unfold signedV
  constructor <;> nlinarith [sq_nonneg (signedRoot h-1), sq_nonneg (signedRoot h+1)]

theorem signedV_analytic (h : ℝ) (hh : 64 ≤ h) : AnalyticAt ℝ signedV h := by
  have hp : 0 < h := by linarith
  have ha : AnalyticAt ℝ (fun z => (z+64)/(z+256)^3) h := by
    fun_prop (disch := positivity)
  have hb := sqrt_analytic_at ha (by positivity)
  unfold signedV signedRoot
  fun_prop (disch := norm_num)

theorem sqrtM_analytic (h : ℝ) (hh : 64 ≤ h) : AnalyticAt ℝ (fun z => √(M z)) h := by
  have hp : 0 < h := by linarith
  refine sqrt_analytic_at ?_ (M_pos h hh)
  unfold M
  exact sqrt_analytic_at (by fun_prop (disch := positivity)) (by positivity)

theorem r_analytic (h : ℝ) (hh : 64 ≤ h) : AnalyticAt ℝ r h := by
  have hp : 0 < h := by linarith
  unfold r
  fun_prop (disch := positivity)

theorem signedV_upper (h : ℝ) (hh : 512 ≤ h) : signedV h = v (p h) := by
  have ha : 0 ≤ signedRoot h := mul_nonneg (sub_nonneg.mpr hh) (sqrt_nonneg _)
  rw [v, ← signedRoot_sq h (by linarith), sqrt_sq ha, signedV]

theorem signedV_lower (h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) : signedV h = 1-v (p h) := by
  have ha : signedRoot h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sqrt_nonneg _)
  rw [v, ← signedRoot_sq h hh, sqrt_sq_eq_abs, abs_of_nonpos ha, signedV]
  ring

theorem v_range (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : v q ∈ Ioo (0:ℝ) 1 := by
  have hs : √(1-q) < 1 := (sqrt_lt (sub_nonneg.mpr hq') zero_le_one).mpr (by linarith)
  unfold v
  constructor <;> linarith [sqrt_nonneg (1-q)]

theorem v_analytic_at (q : ℝ) (hq : q < 1) : AnalyticAt ℝ v q := by
  have hs : AnalyticAt ℝ (fun z => √(1-z)) q :=
    sqrt_analytic_at (by fun_prop) (sub_pos.mpr hq)
  unfold v
  fun_prop (disch := norm_num)

theorem v_pos (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : 0 < v q := (v_range q hq hq').1

theorem v_le_half (q : ℝ) : v q ≤ 1/2 := by
  unfold v
  linarith [sqrt_nonneg (1-q)]

theorem v_deriv (q : ℝ) (hq : q < 1) : HasDerivAt v (1/(4*√(1-q))) q := by
  have hp := sub_pos.mpr hq
  have h := ((hasDerivAt_id' q).const_sub 1).sqrt hp.ne'
  refine ((h.const_sub 1).div_const 2).congr_deriv ?_
  field_simp
  norm_num

end Sun518.MS
