import Sun518.Base
import Sun518.TopEdge
import Mathlib.Order.Filter.Curry

/-! # Iterated limits and integrability on finite intervals -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Sun518

instance mesh_neBot : mesh.NeBot := by
  rw [← frequently_true_iff_neBot, mesh, frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (frequently_true_iff_neBot _).mpr inferInstance).frequently

theorem tendsto_mesh {F : ℕ × ℝ → ℝ} {f : ℕ → ℝ} {a : ℝ}
    (hF : ∀ N, Tendsto (fun H => F (N,H)) atTop (𝓝 (f N)))
    (hf : Tendsto f atTop (𝓝 a)) : Tendsto F mesh (𝓝 a) := by
  refine tendsto_def.mpr fun s hs => mem_curry_iff.mpr ?_
  exact (hf.eventually (eventually_eventually_nhds.mpr hs)).mono fun N hN => (hF N).eventually hN

theorem mesh_fst : Tendsto Prod.fst mesh atTop :=
  tendsto_fst.mono_left curry_le_prod

theorem mesh_snd : Tendsto Prod.snd mesh atTop :=
  tendsto_snd.mono_left curry_le_prod

private theorem expL_cont {q : ℝ → ℝ} {h : ℝ} (hq : 0 < q h)
    (hc : ContinuousAt q h) (t : ℝ) :
    ContinuousAt (fun z => Real.exp (t * L (q z))) h :=
  (continuousAt_const.mul ((hc.div_const 1728).log (by positivity))).rexp

theorem int_of_ge {H : ℝ} (hH : 64 ≤ H) {f : ℝ → ℝ}
    (hf : ∀ h, 64 ≤ h → ContinuousAt f h) :
    IntervalIntegrable f volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hH]
  exact fun h hh => (hf h hh.1).continuousWithinAt

theorem fi_int (s t H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => fi s t h N) volume 64 H :=
  int_of_ge hH fun h hh =>
    ((((expL_cont (p_pos h hh) (p_deriv h hh).continuousAt t).mul (lp_cont h hh)).mul
      (M_deriv h hh).continuousAt).mul
      (weight_sum_continuousAt (r_pos h hh) (r_deriv h hh).continuousAt s N)).add
      (base_cont s t h hh)

theorem fc_int (s t H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => fc s t h N) volume 64 H :=
  int_of_ge hH fun h hh =>
    ((((continuousAt_const.mul (lr_cont h hh)).div
      (M_deriv h hh).continuousAt (M_pos h hh).ne').mul
      (expL_cont (r_pos h hh) (r_deriv h hh).continuousAt s)).mul
      (weight_sum_continuousAt (p_pos h hh) (p_deriv h hh).continuousAt t N)).add
      (continuousAt_const.mul (base_cont s t h hh))

end Sun518
