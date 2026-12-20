import Manuscript.CoeffHom
import Manuscript.TaylorAsym
import Manuscript.HomBasis

/-! # Identifying the first three Taylor coefficients at ordinary points

The forcing term vanishes through degree two. Each coefficient is therefore
a homogeneous solution, and the asymptotic at zero determines it uniquely.
-/

noncomputable section
open Filter Set Topology Asymptotics
namespace Sun518.MS

theorem tc_eq_phi (j : ℕ) (hj : j ≤ 2) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    tc j 0 q = phi j q := by
  have hf (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Hom (fun z => 1 * tc j 0 z + (-1) * phi j z) x :=
    hom_linear 1 (-1) (Eventually.mono (Ioo_mem_nhds hx hx') fun z hz => tc_hom j hj z hz.1 hz.2)
      (phi_hom_near j hx hx')
  have h := ((tc_asym j hj).sub (phi_asym j hj)).trans_tendsto log_error_limit
  have hz : Tendsto (fun z => 1 * tc j 0 z + (-1) * phi j z) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    h.congr' (Eventually.of_forall fun _ => by ring)
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using hom_unique hf hz q hq hq'

theorem fixed_local (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 → ∀ q ∈ Icc a b,
      |F t q - (phi 0 q + t*phi 1 q + t^2*phi 2 q)| ≤ C*t^3 := by
  obtain ⟨C, hC, h⟩ := local_quad 0 (by decide) a b ha hab hb
  refine ⟨C, hC, fun t ht ht' q hq => ?_⟩
  have he (j : ℕ) (hj : j ≤ 2) := tc_eq_phi j hj q (ha.trans_le hq.1) (hq.2.trans_lt hb)
  rw [← he 0 (by decide), ← he 1 (by decide), ← he 2 (by decide)]
  exact h t ht ht' q hq

theorem fixed_from_series (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (fun t => F t q - (phi 0 q + t*phi 1 q + t^2*phi 2 q))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  obtain ⟨C, _, h⟩ := fixed_local q ((q+1)/2) hq (by linarith) (by linarith)
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/16 by norm_num)] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact h t ht.1 ht.2 q ⟨le_rfl, by linarith⟩

end Sun518.MS
