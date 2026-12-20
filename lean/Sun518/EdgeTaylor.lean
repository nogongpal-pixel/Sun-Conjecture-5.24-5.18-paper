import Sun518.Stencil
import Sun518.MomTaylor

/-! # Sixth-order error estimate for projection at the common point

The stencil is exact on polynomials through degree five. Apply it to the
first input of the bilinear pairing, whose second input remains bounded. -/

noncomputable section
open Asymptotics Filter Topology
namespace Sun518

private theorem proj_poly (j : ℕ) (hj : j ≤ 2) (c : ℕ → ℝ) (t : ℝ) :
    (∑ i, wt j i * (∑ k ∈ Finset.range 6, (pt i * t)^k * c k)) = t^j * c j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk (k : ℕ) (h : k ∈ Finset.range 6) :
      ∑ i, wt j i * ((pt i * t)^k * c k) = if j = k then t^k * c k else 0 := by
    have hk' := Finset.mem_range.mp h
    calc
      _ = (∑ i, wt j i * pt i^k) * (t^k * c k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
      _ = _ := by rw [wt_pow j k hj (by omega), ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl hk, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

private theorem mom_taylor_six (i : ℕ) :
    (fun t => mom t i - ∑ k ∈ Finset.range 6, t^k * vec k i) =O[𝓝 (0:ℝ)] (fun t => t^6) := by
  obtain ⟨s, hs, hs'⟩ := (mom_smooth i).contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  have h0 : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (n := 6) (convex_ball (0 : ℝ) r) h0 (hs'.mono hr')
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at ht
  simp only [sub_zero] at ht
  have hc := (isBigO_refl (fun t : ℝ => t^6) (𝓝 0)).const_mul_left (vec 6 i)
  refine (ht.isBigO.add hc).congr_left fun t => ?_
  rw [taylor_within_apply, Finset.sum_range_succ]
  simp only [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, smul_eq_mul, sub_zero, vec]
  have hw (k : ℕ) : (k.factorial:ℝ)⁻¹ * t^k * iteratedDeriv k (fun t => mom t i) 0 =
      t^k * (iteratedDeriv k (fun t => mom t i) 0 / k.factorial) := by ring
  simp only [hw]
  ring

private theorem mom_proj (j : ℕ) (hj : j ≤ 2) (k : ℕ) :
    (fun t => proj (wt j) (fun s => mom s k) t - t^j * vec j k) =O[𝓝[>] (0:ℝ)]
      (fun t => t^6) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi (i : Fin 6) :
      (fun t => wt j i * (mom (pt i * t) k -
          ∑ l ∈ Finset.range 6, (pt i * t)^l * vec l k)) =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
    have hp := hx.const_mul (pt i)
    rw [mul_zero] at hp
    have hs := (mom_taylor_six k).comp_tendsto hp
    refine (hs.trans ?_).const_mul_left (wt j i)
    simpa only [Function.comp_def, mul_pow] using
      (isBigO_refl (fun t : ℝ => t^6) (𝓝[>] 0)).const_mul_left (pt i^6)
  refine (IsBigO.sum (s := Finset.univ) (fun i _ => hi i)).congr_left ?_
  intro t
  simp only [mul_sub, Finset.sum_sub_distrib, proj]
  rw [proj_poly j hj (fun l => vec l k)]

private theorem edge_columns (x y : ℕ → ℝ) :
    edgeForm x y = ∑ i ∈ Finset.range 3, x i * edgeForm (fun j => if j = i then 1 else 0) y := by
  norm_num [Finset.sum_range_succ, edgeForm]
  ring

theorem edge_proj (j : ℕ) (hj : j ≤ 2) (y : ℝ → ℝ) (hy : Tendsto y (𝓝[>] 0) (𝓝 0)) :
    (fun t => proj (wt j) (fun s => edge s (y t)) t - t^j * e j (y t)) =O[𝓝[>] (0:ℝ)]
      (fun t => t^6) := by
  let z (i : ℕ) : ℕ → ℝ := fun k => if k = i then 1 else 0
  have hc (i : ℕ) : ContinuousAt (fun s => edgeForm (z i) (mom s)) 0 := by
    have hm (k : ℕ) := (mom_smooth k).continuousAt
    unfold edgeForm
    fun_prop
  have hb (i : ℕ) :
      (fun t => (proj (wt j) (fun s => mom s i) t - t^j * vec j i) * edgeForm (z i) (mom (y t)))
        =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
    refine ((mom_proj j hj i).mul (((hc i).tendsto.comp hy).isBigO_one ℝ)).congr_right ?_
    exact fun _ => mul_one _
  refine (IsBigO.sum (s := Finset.range 3) (fun i _ => hb i)).congr_left ?_
  intro t
  simp only [edge, e, proj, edge_columns (mom _) _, edge_columns (vec _) _, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Sun518
