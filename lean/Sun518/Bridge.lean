import Sun518.Project
import Sun518.Finish
import Sun518.EdgeTaylor

/-! # From integral limits to the four expansions needed for the Gram argument -/
noncomputable section
open Filter Topology Asymptotics
namespace Sun518

def Rectangular : Prop := ∀ (s t : ℝ), 0 < s → 0 ≤ t → t ≤ 1 →
  Tendsto (boxRes s t) mesh (𝓝 0)
def Triangular : Prop := ∀ t : ℝ, 0 < t → t < 1/12 →
  Tendsto (fun z => edge t t/2 + t^3 * IX t t z - t^2/3) mesh (𝓝 (S t/(375*J t^2)))

private theorem Z_lim (hb : Rectangular) (j : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    Tendsto (Z j t) mesh (𝓝 0) := by
  have h (i : Fin 6) := (hb (pt i*t) t (mul_pos (pt_pos i) ht) ht.le ht').const_mul (wt j i)
  simpa only [Z, proj, mul_zero, Finset.sum_const_zero] using
    tendsto_finset_sum (f := fun i z => wt j i * boxRes (pt i*t) t z)
      (a := fun i => wt j i * 0) Finset.univ (fun i _ => h i)

private theorem small_shift : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ t ∧ t < 1/16 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))]
    with t ht ht' using ⟨(Set.mem_Ioi.mp ht).le, ht'⟩

theorem resid_bound (hc : Controlled CX) (j : ℕ) (hj : j ≤ 2) : Vanish 6 (resid j) := by
  have h1 := (edge_proj j hj (fun t => t) (tendsto_id.mono_left nhdsWithin_le_nhds)).comp_tendsto rays_fst
  have h0 := (edge_proj j hj (fun _ => 0) tendsto_const_nhds).comp_tendsto rays_fst
  have b1 := mul_cube (hc 3 (cw j) (cancels_cw j hj) (fun t => t) small_shift)
  have b0 := mul_cube (hc 3 (cw j) (cancels_cw j hj) (fun _ => 0)
    (Eventually.of_forall fun _ => by norm_num))
  refine ((h0.add b0).sub (mul_J bounded_J (h1.add b1))).congr_left ?_
  intro a
  simp only [resid, D, Z_eq j hj, Function.comp_apply, Y]
  ring


theorem D_bound (hb : Rectangular) (hc : Controlled CX) (hi : Controlled IX)
    (j : ℕ) (hj : j ≤ 2) :
    D j =O[𝓝[>] (0:ℝ)] (fun t => t^(3+j)) := by
  have hw := mul_J bounded_J (mul_cube (hi j (wt j) (cancels_wt j hj) (fun t => t) small_shift))
  have hr := vanish_lower (resid_bound hc j hj) (by omega : 3+j < 6)
  have hd : Vanish (3+j) (fun a => D j a.1 - Z j a.1 a.2) := by
    refine (hr.sub hw).congr_left fun a => ?_
    unfold resid W
    ring
  apply pass_mesh hd
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht'
  simpa using (tendsto_const_nhds (x := D j t)).sub
    (Z_lim hb j t (Set.mem_Ioi.mp ht) (Set.mem_Iio.mp ht').le)

def combo (t : ℝ) :=
  S t / 375 - (J t * (e 0 0 + t * e 1 0 + t^2 * (e 2 0 - 4)) +
      J t^2 * (8/3*t^2 - (e 0 t + t * e 1 t + t^2 * e 2 t) + (1/2)*edge t t))

def joint (t : ℝ) (z : ℕ × ℝ) :=
  J t * ((D 0 t + D 1 t + D 2 t) + J t*t^3 * IX t t z - (Z 0 t z + Z 1 t z + Z 2 t z))

theorem joint_bound (hc : Controlled CX) (hi : Controlled IX) :
    Vanish 6 (fun a => joint a.1 a.2) := by
  have h3 := mul_J bounded_J (mul_cube (hi 3 total cancels_total (fun t => t) small_shift))
  have h6 := (((resid_bound hc 0 (by decide)).add (resid_bound hc 1 (by decide))).add
    (resid_bound hc 2 (by decide))).sub h3
  refine (mul_J bounded_J h6).congr_left fun a => ?_
  simp only [resid, total_eq, joint]
  ring

theorem joint_limit (hb : Rectangular) (ht : Triangular)
    (t : ℝ) (hp : 0 < t) (hs : t < 1/12) :
    Tendsto (joint t) mesh (𝓝 (combo t)) := by
  have hz (j : ℕ) := Z_lim hb j t hp (by linarith)
  have htri := ((ht t hp hs).sub_const (edge t t/2 - t^2/3)).const_mul (J t)
  have h := (((tendsto_const_nhds (x := D 0 t + D 1 t + D 2 t)).add htri).sub
    (((hz 0).add (hz 1)).add (hz 2))).const_mul (J t)
  convert h using 2
  · unfold joint
    ring
  · have hj := (J_pos t hp.le).ne'
    norm_num [combo, D, pol]
    field_simp
    ring


/-- The four integral estimates imply the full expansion to order five. -/
theorem expansion_of_flux (hb : Rectangular) (ht : Triangular)
    (hc : Controlled CX) (hi : Controlled IX) : Expansion := by
  apply expansion_of_reduction
  apply finish
  · apply cancel_pow (j := 0)
    exact (D_bound hb hc hi 0 (by decide)).congr_left fun t => by
      norm_num [D, pol]
  · apply cancel_pow (j := 1)
    exact (D_bound hb hc hi 1 (by decide)).congr_left fun t => by
      norm_num [D, pol]
      ring
  · apply cancel_pow (j := 2)
    exact (D_bound hb hc hi 2 (by decide)).congr_left fun t => by
      norm_num [D, pol]
      ring
  · apply pass_mesh (joint_bound hc hi)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))]
      with t ht₁ ht₂ using joint_limit hb ht t (Set.mem_Ioi.mp ht₁) (Set.mem_Iio.mp ht₂)

end Sun518
