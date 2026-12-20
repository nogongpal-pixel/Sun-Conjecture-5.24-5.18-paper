import Sun518.FinishDefs
import Sun518.Frames
import Sun518.Combine

/-! # Final assembly from the three transformed pairings

Their low-order expansions first determine the edge pairing on a normalized
frame. Completing the square then leaves a pairing of two cubic remainders.
-/

noncomputable section
open Real Filter Asymptotics
open scoped Topology

namespace Sun518

private theorem mul_error {f g : ℝ → ℝ} {n : ℕ}
    (hf : ContinuousAt f 0) (hg : g =O[𝓝[>] (0:ℝ)] (fun t => t^n)) :
    (fun t => f t * g t) =O[𝓝[>] (0:ℝ)] (fun t => t^n) := by
  simpa only [one_mul] using
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).mul hg

private theorem leading_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContinuousAt f 0)
    (h : (fun t => f t * t^n) =O[𝓝[>] (0:ℝ)] (fun t => t^(n+1))) : f 0 = 0 := by
  have he : f =O[𝓝[>] (0:ℝ)] (fun t => t) := by
    obtain ⟨c,hc⟩ := isBigO_iff.mp h
    apply IsBigO.of_bound c
    filter_upwards [hc, self_mem_nhdsWithin] with t ht ht'
    have hp : 0 < ‖t^n‖ := norm_pos_iff.mpr (pow_ne_zero n (Set.mem_Ioi.mp ht').ne')
    rw [norm_mul, pow_succ', norm_mul, ← mul_assoc, mul_le_mul_iff_left₀ hp] at ht
    exact ht
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (he.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))

private theorem J_second :
    (fun t => J t - (1 + 2*π^2*t^2)) =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have h := J_expansion.trans
    ((isLittleO_pow_pow (by decide : 3 < 4)).mono nhdsWithin_le_nhds).isBigO
  exact (h.sub (isBigO_const_mul_self (62*zeta3) _ _)).congr_left fun t => by ring

theorem bounded_J : J =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := by
  have hzero := J_second.trans_tendsto (by
    simpa using ((continuous_id'.pow 3 : Continuous (fun t : ℝ => t^3)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hpoly : Continuous (fun t : ℝ => 1 + 2*π^2*t^2) := by fun_prop
  exact ((hzero.add ((hpoly.tendsto 0).mono_left nhdsWithin_le_nhds)).isBigO_one ℝ).congr_left
    fun t => by ring

/-- If multiplying by `J` makes the shifted terms vanish through order two,
the linear term is zero and the quadratic term is fixed by the constant. -/
private theorem identify_coeffs {f : ℝ → ℝ} {a b c : ℝ}
    (hf : (fun t => f t - (a + t*b + t^2*c)) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (hJf : (fun t => J t * f t - a) =O[𝓝[>] (0:ℝ)] (fun t => t^3)) :
    b = 0 ∧ c = -2*π^2*a := by
  have h₁ := (bounded_J.mul hf).congr_right (g₂ := fun t => t^3) (fun t => one_mul _)
  have h₂ := mul_error (f := fun t => a + t*b + t^2*c) (by fun_prop) J_second
  have h₃ := mul_error (f := fun t => 2*π^2*(b + t*c)) (by fun_prop)
    (isBigO_refl (fun t : ℝ => t^3) (𝓝[>] 0))
  have h := ((hJf.sub h₁).sub h₂).sub h₃
  have hb : b = 0 := by
    have hz := leading_zero (n := 1) (f := fun t => b + t*(c + 2*π^2*a)) (by fun_prop)
      ((h.trans ((isLittleO_pow_pow (by decide : 1+1 < 3)).mono nhdsWithin_le_nhds).isBigO).congr_left
        fun t => by ring)
    simpa using hz
  have hc := leading_zero (n := 2) (f := fun _ => c + 2*π^2*a) (by fun_prop)
    (h.congr_left fun t => by rw [hb]; ring)
  exact ⟨hb, by linarith⟩

private def E (i j : ℕ) := edgeForm (vec i) (vec j)

private theorem E_symm (i j : ℕ) : E i j = E j i := by
  unfold E edgeForm
  ring

private theorem e_at_zero (i : ℕ) : e i 0 = E i 0 := by
  have h : vec 0 = mom 0 := by ext; simp [vec]
  rw [E, e, h]

section
variable (mom_taylor : ∀ i : ℕ, (fun t => mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i))
  =O[𝓝[>] (0:ℝ)] (fun t => t^3))
include mom_taylor

private theorem e_taylor (j : ℕ) :
    (fun t => e j t - (E j 0 + t*E j 1 + t^2*E j 2)) =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have h₀ := (mom_taylor 0).const_mul_left ((196*vec j 2 + 15*vec j 1 - 3*vec j 0)/125)
  have h₁ := (mom_taylor 1).const_mul_left ((196*vec j 1 + 15*vec j 0)/125)
  have h₂ := (mom_taylor 2).const_mul_left (196*vec j 0/125)
  refine ((h₀.add h₁).add h₂).congr_left fun t => ?_
  unfold E e edgeForm
  ring

private def err (t : ℝ) (i : ℕ) := mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i)

private theorem err_square :
    (fun t => edgeForm (err t) (err t)) =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
  have h (i j : ℕ) : (fun t => err t i * err t j) =O[𝓝[>] (0:ℝ)] (fun t => t^6) :=
    ((mom_taylor i).mul (mom_taylor j)).congr_right (fun t => by ring)
  have h₂ := (((h 2 0).add (h 1 1)).add (h 0 2)).const_mul_left (196/125)
  have h₁ := ((h 1 0).add (h 0 1)).const_mul_left (15/125)
  have h₀ := (h 0 0).const_mul_left (3/125)
  refine ((h₂.add h₁).sub h₀).congr_left fun t => ?_
  unfold edgeForm
  ring

end

set_option maxHeartbeats 800000 in
private theorem complete_square (t : ℝ) :
    1/2*edge t t - (e 0 t + t*e 1 t + t^2*e 2 t) =
      1/2*edgeForm (err t) (err t) -
      1/2*(E 0 0 + 2*t*E 0 1 + t^2*(2*E 0 2 + E 1 1) + 2*t^3*E 1 2 + t^4*E 2 2) := by
  unfold edge e E edgeForm err
  ring

/-- Combine the three low-order identities and the sixth-order identity
using the normalization and the cubic moment remainder. -/
theorem finish_of_gram
    (mom_taylor : ∀ i : ℕ, (fun t => mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (gram00 : selfForm (vec 0) (vec 0) = 0) (gram01 : selfForm (vec 0) (vec 1) = 0)
    (gram02 : selfForm (vec 0) (vec 2) = 1) (gram11 : selfForm (vec 1) (vec 1) = -1)
    (h0 : (fun t => J t * (e 0 t - t^2) - e 0 0) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (h1 : (fun t => J t * (e 1 t + 2*t) - e 1 0) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (h2 : (fun t => J t * (e 2 t - 4) - (e 2 0 - 4)) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (hS : (fun t => S t / 375 - (J t * (e 0 0 + t * e 1 0 + t^2 * (e 2 0 - 4)) +
      J t^2 * (8/3*t^2 - (e 0 t + t * e 1 t + t^2 * e 2 t) + (1/2)*edge t t)))
      =O[𝓝[>] (0:ℝ)] (fun t => t^6)) : Reduction := by
  rw [e_at_zero] at h0 h1 h2
  obtain ⟨h01,h02⟩ := identify_coeffs (f := fun t => e 0 t - t^2)
    (b := E 0 1) (c := E 0 2 - 1)
    ((e_taylor mom_taylor 0).congr_left fun t => by ring) h0
  obtain ⟨h11,h12⟩ := identify_coeffs (f := fun t => e 1 t + 2*t)
    (b := E 1 1 + 2) (c := E 1 2)
    ((e_taylor mom_taylor 1).congr_left fun t => by ring) h1
  have h22 := (identify_coeffs (f := fun t => e 2 t - 4)
    (b := E 2 1) (c := E 2 2)
    ((e_taylor mom_taylor 2).congr_left fun t => by ring) h2).2
  have h11' : E 1 1 = -2 := by linarith
  have h02' : E 0 2 = 1 - 2*π^2 * E 0 0 := by linarith
  rw [E_symm 1 0, h01, mul_zero] at h12
  rw [E_symm 2 0] at h22
  have h00 : E 0 0 = 1/(2*π^2) := frame_value (vec 0) (vec 1) (vec 2)
    gram00 gram01 gram02 gram11 h01 h11' h12 h02' h22
  rw [h00, mul_one_div_cancel (by positivity : 2*π^2 ≠ 0), sub_self] at h02'
  rw [h02'] at h22
  have he := (((bounded_J.pow 2).mul (err_square mom_taylor)).const_mul_left (1/2)).congr_right
    (g₂ := fun t => t^6) (fun t => by ring)
  unfold Reduction
  refine (hS.add he).congr_left fun t => ?_
  have hsq := complete_square t
  rw [h00, h01, h02', h11', h12, h22] at hsq
  rw [e_at_zero, e_at_zero, e_at_zero, E_symm 1 0, E_symm 2 0, h00, h01, h02']
  rw [show 8/3*t^2 - (e 0 t + t*e 1 t + t^2*e 2 t) + 1/2*edge t t =
    8/3*t^2 + (1/2*edge t t - (e 0 t + t*e 1 t + t^2*e 2 t)) by ring, hsq]
  field_simp [pi_ne_zero]
  ring

end Sun518
