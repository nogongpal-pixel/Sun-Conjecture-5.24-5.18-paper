import Sun518.Rectangle
import Sun518.Endpoints
import Sun518.FluxCont
import Sun518.Errors
import Sun518.Analytic

/-! # Integrated triangular and rectangular identities

We integrate at fixed truncation index and then take iterated limits.
For the rectangle, subtract the unshifted second argument before
passing to the limit, retaining the cancellation at `p = 1`.
-/

noncomputable section
open Filter Topology intervalIntegral Finset
open MeasureTheory (volume)
namespace Sun518

/-- A value of an integral together with its integrability witness. -/
private structure Eval (H : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  int : IntervalIntegrable f volume 64 H
  eq : (∫ h in (64:ℝ)..H, f h) = x

namespace Eval

variable {H : ℝ} {f g : ℝ → ℝ} {x y : ℝ}

private theorem add (a : Eval H f x) (b : Eval H g y) :
    Eval H (fun h => f h + g h) (x+y) :=
  ⟨a.int.add b.int, (integral_add a.int b.int).trans (congrArg₂ (· + ·) a.eq b.eq)⟩

private theorem sub (a : Eval H f x) (b : Eval H g y) :
    Eval H (fun h => f h - g h) (x-y) :=
  ⟨a.int.sub b.int, (integral_sub a.int b.int).trans (congrArg₂ (· - ·) a.eq b.eq)⟩

private theorem scale (a : Eval H f x) (c : ℝ) :
    Eval H (fun h => c * f h) (c*x) :=
  ⟨a.int.const_mul c, (integral_const_mul c f).trans (congrArg (c * ·) a.eq)⟩

private theorem ftc (a : Eval H f x) (hH : 64 ≤ H)
    (hd : ∀ h, 64 ≤ h → HasDerivAt g (f h) h) : g H - g 64 = x :=
  (integral_eq_sub_of_hasDerivAt (fun h hh => hd h ((Set.uIcc_of_le hH ▸ hh :
    h ∈ Set.Icc 64 H).1)) a.int).symm.trans a.eq

end Eval

private def baseX (s t : ℝ) (z : ℕ × ℝ) := ∫ h in (64:ℝ)..z.2, base s t h
private def rX (s t : ℝ) (z : ℕ × ℝ) := ∫ h in (64:ℝ)..z.2, errR s t h z.1
private def pX (s t : ℝ) (z : ℕ × ℝ) := ∫ h in (64:ℝ)..z.2, errP s t h z.1

variable {H : ℝ}

private theorem evalI (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => fi s t h N) (IX s t (N,H)) :=
  ⟨fi_int s t H hH N, rfl⟩

private theorem evalC (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => fc s t h N) (CX s t (N,H)) :=
  ⟨fc_int s t H hH N, rfl⟩

private theorem evalB (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (base s t) (baseX s t (N,H)) :=
  ⟨int_of_ge hH (base_cont s t), rfl⟩

private theorem evalR (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => errR s t h N) (rX s t (N,H)) :=
  ⟨errR_int s t H hH N, rfl⟩

private theorem evalP (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => errP s t h N) (pX s t (N,H)) :=
  ⟨errP_int s t H hH N, rfl⟩

private def reg (s t h : ℝ) (N : ℕ) :=
  s^3 * (fc s t h N - 8 * base s t h) + t^3 * (fi s t h N - base s t h) - errR s t h N

private def regX (s t : ℝ) (z : ℕ × ℝ) :=
  s^3 * (CX s t z - 8 * baseX s t z) + t^3 * (IX s t z - baseX s t z) - rX s t z

private theorem evalReg (s t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => reg s t h N) (regX s t (N,H)) :=
  ((((evalC s t N hH).sub ((evalB s t N hH).scale 8)).scale (s^3)).add
    (((evalI s t N hH).sub (evalB s t N hH)).scale (t^3))).sub (evalR s t N hH)

private theorem box_integral (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (N : ℕ) (hH : 64 ≤ H) :
    (J t * box s t H N - box s 0 H N) - (J t * box s t 64 N - box s 0 64 N) =
      J t * regX s t (N,H) - regX s 0 (N,H) - pX s t (N,H) := by
  refine ((((evalReg s t N hH).scale (J t)).sub (evalReg s 0 N hH)).sub
    (evalP s t N hH)).ftc (g := fun h => J t * box s t h N - box s 0 h N) hH ?_
  refine fun h hh => (((box_deriv hs ht hh N).const_mul (J t)).fun_sub
    (box_deriv hs le_rfl hh N)).congr_deriv ?_
  simp only [reg, fc, fi, errR, errP, fN, add_sub_cancel_right, add_zero]
  ring

/-- The defect in a single rectangle, before subtracting the argument zero. -/
private def defect (s t : ℝ) (z : ℕ × ℝ) :=
  edge s t - (4*s^2 - 2*s*t + t^2) + s^3*CX s t z + t^3*IX s t z - regX s t z
    + (box s t z.2 z.1 - box s t 64 z.1)

private theorem defect_limit (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (defect s t) mesh (𝓝 0) := by
  have hbox : Tendsto (fun z : ℕ × ℝ => box s t z.2 z.1) mesh (𝓝 0) :=
    tendsto_mesh (f := fun _ => 0) (tendsto_box_atTop s t hs ht) tendsto_const_nhds
  have hb := (base_limit s t hs ht).comp mesh_snd
  have hv := ((((hb.const_mul (8*s^3+t^3)).sub_const (4*s^2 - 2*s*t + t^2)).add
    (errR_limit s t hs ht ht')).add hbox).add
    (((tendsto_box_64 s t hs ht).comp mesh_fst).const_sub (edge s t))
  have hp : (8*s^3+t^3) * (1 / (2*s+t)) = 4*s^2 - 2*s*t + t^2 := by
    field_simp
    ring
  simp only [hp, sub_self, add_zero] at hv
  refine hv.congr' (Eventually.of_forall fun z => ?_)
  simp only [defect, regX, baseX, rX, Function.comp_apply]
  ring

theorem box_limit (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun z => J t * (edge s t - (4*s^2 - 2*s*t + t^2) + s^3*CX s t z + t^3*IX s t z)
      - (edge s 0 - 4*s^2 + s^3*CX s 0 z)) mesh (𝓝 0) := by
  have hp : Tendsto (pX s t) mesh (𝓝 0) := errP_limit s t hs ht ht'
  have hv := (((defect_limit s t hs ht ht').const_mul (J t)).sub
    (defect_limit s 0 hs le_rfl zero_le_one)).add hp
  simp only [mul_zero, sub_zero, add_zero] at hv
  refine hv.congr' ((mesh_snd.eventually (eventually_ge_atTop (64:ℝ))).mono fun z hz => ?_)
  unfold defect
  linear_combination box_integral s t hs ht z.1 hz

private def radial (t : ℝ) (n : ℕ) (h : ℝ) :=
  Up h * (b t n ^ 2 * (r h * p h) ^ ((n:ℝ)+t) * Q (n+t))

private def radialX (t : ℝ) (z : ℕ × ℝ) :=
  ∑ n ∈ range z.1, ∫ h in (64:ℝ)..z.2, radial t n h

private theorem radial_limit (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (radialX t) mesh (𝓝 (S t / J t^2)) := by
  refine tendsto_mesh (f := fun N => (∑ n ∈ range N, g (n+t)) / J t^2) ?_
    ((summable_g t ht ht').hasSum.tendsto_sum_nat.div_const _)
  simp only [sum_div]
  exact fun N => tendsto_finset_sum (f := fun n H => ∫ h in (64:ℝ)..H, radial t n h)
    (range N) (fun n _ => radial_h t ht.le n)

private theorem radial_int (t : ℝ) (n : ℕ) (hH : 64 ≤ H) :
    IntervalIntegrable (radial t n) volume 64 H := by
  refine int_of_ge hH fun h hh => ?_
  have hc : ContinuousAt Up h := by
    have : 0 < h := by linarith
    have hm := M_pos h hh
    unfold Up
    exact (by fun_prop : ContinuousAt (fun x : ℝ => 200 * (x+64)) h).div
      (((M_deriv h hh).continuousAt.mul (by fun_prop)).mul (by fun_prop)) (by positivity)
  exact hc.mul ((continuousAt_const.mul
    (((r_deriv h hh).continuousAt.mul (p_deriv h hh).continuousAt).rpow_const
      (.inl (mul_pos (r_pos h hh) (p_pos h hh)).ne'))).mul continuousAt_const)

private theorem evalRadial (t : ℝ) (N : ℕ) (hH : 64 ≤ H) :
    Eval H (fun h => ∑ n ∈ range N, radial t n h) (radialX t (N,H)) := by
  refine ⟨?_, integral_finset_sum (f := radial t) (fun n _ => radial_int t n hH)⟩
  simpa only [← Finset.sum_apply] using
    IntervalIntegrable.sum (range N) (f := radial t) (fun n _ => radial_int t n hH)

private theorem tri_integral (t : ℝ) (ht : 0 < t) (N : ℕ) (hH : 64 ≤ H) :
    tri t H N - tri t 64 N =
      t^3 * (IX t t (N,H) - baseX t t (N,H)) - 1/375 * radialX t (N,H) - rX t t (N,H) := by
  refine (((((evalI t t N hH).sub (evalB t t N hH)).scale (t^3)).sub
    ((evalRadial t N hH).scale (1/375))).sub (evalR t t N hH)).ftc
    (g := fun h => tri t h N) hH fun h hh => (tri_deriv ht hh N).congr_deriv ?_
  simp only [fi, fN, errR, add_sub_cancel_right, radial, ← mul_sum]
  ring

theorem tri_limit (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (fun z => edge t t / 2 + t^3 * IX t t z - t^2/3)
      mesh (𝓝 (S t / (375 * J t^2))) := by
  have htri : Tendsto (fun z : ℕ × ℝ => tri t z.2 z.1) mesh (𝓝 0) :=
    tendsto_mesh (f := fun _ => 0) (tri_top t ht) tendsto_const_nhds
  have hr : Tendsto (rX t t) mesh (𝓝 0) := errR_limit t t ht ht.le (by linarith)
  have hb : Tendsto (baseX t t) mesh (𝓝 (1/(2*t+t))) :=
    (base_limit t t ht ht.le).comp mesh_snd
  have hv := (((htri.add hr).add ((hb.const_mul (t^3)).sub_const (t^2/3))).add
    (((tendsto_tri_64 t ht).comp mesh_fst).const_sub (edge t t / 2))).add
    ((radial_limit t ht ht').const_mul (1/375))
  have hp : t^3 * (1/(2*t+t)) = t^2/3 := by
    field_simp
    norm_num
  simp only [hp, sub_self, zero_add, div_mul_div_comm, one_mul, Function.comp_apply] at hv
  refine hv.congr' ((mesh_snd.eventually (eventually_ge_atTop (64:ℝ))).mono fun z hz => ?_)
  linear_combination tri_integral t ht z.1 hz

end Sun518
