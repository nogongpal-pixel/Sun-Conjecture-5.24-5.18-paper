import Manuscript.Shift
import Manuscript.JetDecay
import Manuscript.LogPhi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Pairing with the shifted series

Green's identity turns each pairing into an antiderivative of a weighted
homogeneous solution. The pairing tends to zero at the lower endpoint.
-/

open Filter Topology Real MeasureTheory
namespace Sun518.MS

private theorem pair_deriv (t : ℝ) (ht : 0 < t) (j : ℕ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasDerivAt (fun x => pair x (jet (F t) x) (jet (phi j) x))
      (t^3 * (density t q * phi j q)) q := by
  refine (green hq (F_regular t ht q hq hq') (phi_hom j hq hq').1).congr_deriv ?_
  rw [(phi_hom j hq hq').2, F_op t ht q hq hq', density]
  ring

private theorem pair_decay (t : ℝ) (ht : 0 < t) (j : ℕ)
    (hphi : ∀ i, i ≤ 2 → Tendsto (fun q => q^t * jet (phi j) q i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun q => pair q (jet (F t) q) (jet (phi j) q)) (𝓝[>] 0) (𝓝 0) := by
  have hd (i k : ℕ) (hi : i ≤ 2 := by decide) (hk : k ≤ 2 := by decide) :
      Tendsto (fun q => jet (F t) q i * jet (phi j) q k) (𝓝[>] 0) (𝓝 0) :=
    ((F_jet_decay t ht i hi).mul (Asymptotics.isBigO_refl _ _)).trans_tendsto (hphi k hk)
  have hz : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [pair, mul_assoc] using
    ((((hz.const_sub 1).mul (((hd 2 0).sub (hd 1 1)).add (hd 0 2))).sub
      ((hz.div_const 2).mul ((hd 1 0).add (hd 0 1)))).sub
        (((hz.const_mul 5).div_const 36).mul (hd 0 0)))

private theorem pair_integral (t b : ℝ) (ht : 0 < t) (hb : 0 < b) (hb' : b < 1)
    (j : ℕ) (hj : j ≤ 2)
    (hphi : ∀ i, i ≤ 2 → Tendsto (fun q => q^t * jet (phi j) q i) (𝓝[>] 0) (𝓝 0)) :
    pair b (jet (F t) b) (jet (phi j) b) =
      t^3 * (∫ q in (0:ℝ)..b, density t q * phi j q) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    (fun q hq => pair_deriv t ht j q hq.1 (hq.2.trans hb'))
    ((phi_density_integrable hb hb'.le ht j hj).const_mul (t^3))
    (pair_decay t ht j hphi)
    (pair_deriv t ht j b hb hb').continuousAt.continuousWithinAt
  simpa only [sub_zero, intervalIntegral.integral_const_mul] using he.symm

theorem match_pair (t b : ℝ) (ht : 0 < t) (hb : 0 < b) (hb' : b < 1) (j : ℕ)
    (_hj : j ≤ 2) :
    (-1:ℝ)^j * pair b (jet (F t) b) (jet (phi (2-j)) b) = abg t b j := by
  rw [pair_integral t b ht hb hb' (2-j) (Nat.sub_le _ _)
    (fun i hi => phi_decay _ (Nat.sub_le _ _) i hi t ht), abg, mul_assoc]

end Sun518.MS
