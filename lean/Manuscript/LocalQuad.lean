import Manuscript.CoeffControl
import Manuscript.EulerBound

/-! # Uniform Taylor estimates on compact subintervals of the ordinary locus -/
noncomputable section
open Filter Set Topology Real
namespace Sun518.MS


theorem tc_bound (j k : ℕ) (_hj : j ≤ 2) (_hk : k ≤ 3)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc a b, |tc j k q| ≤ C :=
  let ⟨K,hK,h⟩ := euler_bound k a b ha hab.le hb
  ⟨K*10^j, by positivity, fun q hq =>
    realCoeff_bound (fun z => thetaC^[k] (Fc z) q) K
      (fun z hz => (Fc_euler_analytic k z (by linarith) q
        (ha.trans_le hq.1) (hq.2.trans_lt hb)).differentiableAt) (h _ hq) _⟩

theorem local_quad (k : ℕ) (_hk : k ≤ 3) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 → ∀ q ∈ Icc a b,
      |jet (F t) q k - (tc 0 k q + t*tc 1 k q + t^2*tc 2 k q)| ≤ C*t^3 :=
  let ⟨K,hK,h⟩ := euler_bound k a b ha hab.le hb
  ⟨3000*K, by positivity, fun t ht ht' q hq =>
    have h0 := ha.trans_le hq.1
    have h1 := hq.2.trans_lt hb
    (euler_ext k t q ht (by linarith) h0 h1) ▸
      realCoeff_bound3 (fun z => thetaC^[k] (Fc z) q) K hK
        (fun z hz => (Fc_euler_analytic k z (by linarith) q h0 h1).differentiableAt)
        (h _ hq) t ht ht'⟩

end Sun518.MS
