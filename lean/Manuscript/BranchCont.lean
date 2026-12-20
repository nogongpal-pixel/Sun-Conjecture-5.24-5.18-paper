import Manuscript.BranchSecond

/-! # Analytic continuation across `h = 512`

The signed root turns the two real branches into a pair of analytic
functions. The identity theorem extends both equalities across the
turning point and interchanges the two Gauss solutions.
-/

noncomputable section
namespace Sun518.MS.Branch
open Real Set Filter Topology

private def gSigned (h : ℝ) : ℝ := H (signedV h)
private def zSigned (h : ℝ) : ℝ := H (1-signedV h)

private theorem gSigned_analytic : AnalyticOnNhd ℝ gSigned (Ici 64) := by
  intro h hh
  have hv := signedV_mem h hh
  exact (H_analytic _ (by rw [abs_of_pos hv.1]; exact hv.2 :
    |signedV h| < 1)).comp (signedV_analytic h hh)

private theorem zSigned_analytic : AnalyticOnNhd ℝ zSigned (Ici 64) := by
  intro h hh
  have hv := signedV_mem h hh
  have he : |1-signedV h| < 1 := by rw [abs_of_pos (sub_pos.mpr hv.2)]; linarith [hv.1]
  have ha : AnalyticAt ℝ (fun x => 1-signedV x) h :=
    analyticAt_const.sub (signedV_analytic h hh)
  exact (H_analytic _ he).comp (f := fun x => 1-signedV x) ha

private theorem pull_analytic (f : ℝ → ℝ)
    (hf : ∀ q : ℝ, 0 < q → q < 1 → AnalyticAt ℝ f q) :
    AnalyticOnNhd ℝ (fun h => √(M h) * f (r h)) (Ici 64) := by
  intro h hh
  exact (sqrtM_analytic h hh).mul ((hf _ (r_pos h hh)
    (lt_of_le_of_lt (r_le_u h hh) (by norm_num [u]))).comp (r_analytic h hh))

theorem continuation
    (upper : ∀ h : ℝ, 512 < h →
      √(M h) * G (r h) = G (p h) ∧ √(M h) * Z (r h) = 2*Z (p h)) :
    (∀ h : ℝ, 512 ≤ h →
      √(M h) * G (r h) = G (p h) ∧ √(M h) * Z (r h) = 2*Z (p h)) ∧
    (∀ h : ℝ, 64 ≤ h → h ≤ 512 →
      √(M h) * G (r h) = Z (p h) ∧ √(M h) * Z (r h) = 2*G (p h)) := by
  have eg : EqOn (fun h => √(M h) * G (r h)) gSigned (Ici 64) := by
    refine (pull_analytic G G_analytic).eqOn_of_preconnected_of_eventuallyEq
      gSigned_analytic isPreconnected_Ici (show (513:ℝ) ∈ Ici 64 by norm_num) ?_
    filter_upwards [eventually_gt_nhds (by norm_num : (512:ℝ) < 513)] with h hh
    rw [(upper h hh).1, gSigned, signedV_upper h hh.le, G]
  have ez : EqOn (fun h => √(M h) * Z (r h)) (fun h => 2*zSigned h) (Ici 64) := by
    have ha : AnalyticOnNhd ℝ (fun h => 2*zSigned h) (Ici 64) :=
      fun h hh => analyticAt_const.mul (zSigned_analytic h hh)
    refine (pull_analytic Z Z_analytic).eqOn_of_preconnected_of_eventuallyEq
      ha isPreconnected_Ici (show (513:ℝ) ∈ Ici 64 by norm_num) ?_
    filter_upwards [eventually_gt_nhds (by norm_num : (512:ℝ) < 513)] with h hh
    rw [(upper h hh).2, zSigned, signedV_upper h hh.le, Z]
  constructor
  · intro h hh
    have hm : h ∈ Ici (64:ℝ) := show 64 ≤ h by linarith
    simpa only [gSigned, zSigned, signedV_upper h hh, G, Z] using And.intro (eg hm) (ez hm)
  · intro h hh hu
    have hm : h ∈ Ici (64:ℝ) := hh
    simpa only [gSigned, zSigned, signedV_lower h hh hu, sub_sub_cancel, G, Z] using
      And.intro (eg hm) (ez hm)

end Sun518.MS.Branch
