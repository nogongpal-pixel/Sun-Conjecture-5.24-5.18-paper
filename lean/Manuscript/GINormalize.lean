import Manuscript.GIConstant
import Manuscript.GaussMellin
import Manuscript.GIEval
import Manuscript.GISmall
import Manuscript.Abel

/-! # Normalization at zero independent of the branch transformations

A Mellin moment of H(1−x) supplies the finite part at its logarithmic
singularity. This is a separate, second-order calculation from the
third-order Mellin transform of Δ used in Section 7.
-/
noncomputable section
open Filter Topology Asymptotics Set Real
open MeasureTheory (volume)
namespace Sun518.MS

private theorem lim_reg {c : ℝ} (hc : (fun q => reg q - c) =O[𝓝[>] (0:ℝ)] (fun q => q)) :
    Tendsto reg (𝓝[>] (0:ℝ)) (𝓝 c) := by
  simpa using (hc.trans_tendsto to_zero).add_const c

theorem GI_integrable (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun x => x^(t-1)*GH x) volume 0 1 :=
  let ⟨_, hc⟩ := reg_const
  let hr := small_integrable _ _ remainderH_cont (remainderH_limit (lim_reg hc)) t ht
  (show (fun x => x^(t-1)*GH x) = (fun x => x^(t-1)*remainderH x - x^(t-1)*log x/(2*π))
    from funext (GH_split t)).symm ▸ hr.sub ((small_log t ht).1.div_const (2*π))

theorem gauss_moment (t : ℝ) (ht : 0 < t) :
    GI t = Gamma t ^ 2 / (Gamma (t+1/6)*Gamma (t+5/6)) :=
  GI_eq (fun u hu => GI_rec u hu GI_integrable (GH_vanish u hu)) GI_integrable t ht

private theorem identify_reg {c : ℝ} (hc : Tendsto reg (𝓝[>] (0:ℝ)) (𝓝 c)) : c = 0 :=
  have ha := small_moment _ _ remainderH_cont (remainderH_limit hc)
  have he : c + log 432/(2*π) = log 432/(2*π) :=
    tendsto_nhds_unique (ha.congr' (near0.mono fun t ht =>
      GI_finite_part t ht.1 (small_integrable _ _ remainderH_cont (remainderH_limit hc) t ht.1)
        (small_log t ht.1).1 (small_log t ht.1).2)) (GI_small gauss_moment)
  by linarith

theorem reg_small : reg =O[𝓝[>] (0:ℝ)] (fun q => q) :=
  let ⟨c,hc⟩ := reg_const
  hc.congr_left fun x => by rw [identify_reg (lim_reg hc), sub_zero]

end Sun518.MS
