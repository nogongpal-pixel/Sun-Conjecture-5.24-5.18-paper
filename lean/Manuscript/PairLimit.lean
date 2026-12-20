import Manuscript.AsymJet
import Manuscript.PullPhi
import Manuscript.JetDecay
import Manuscript.PullGreen

/-! # The Green pairing matrix from the logarithmic asymptotics

The Green pairing of two homogeneous solutions is constant. To evaluate
it at the singular endpoint, replace each jet by its leading logarithmic
polynomial and cancel the terms of positive logarithmic degree.
-/

noncomputable section
open Real Filter Topology Asymptotics Set
namespace Sun518.MS

theorem hom_pair_const {f g : ℝ → ℝ}
    (hf : ∀ q : ℝ, 0 < q → q < 1 → Hom f q)
    (hg : ∀ q : ℝ, 0 < q → q < 1 → Hom g q)
    {q b : ℝ} (hq : 0 < q) (hq' : q < 1) (hb : 0 < b) (hb' : b < 1) :
    pair q (jet f q) (jet g q) = pair b (jet f b) (jet g b) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun y => pair y (jet f y) (jet g y)) 0 x := by
    simpa only [(hf x hx.1 hx.2).2, (hg x hx.1 hx.2).2, mul_zero, add_zero, zero_div]
      using green hx.1 (hf x hx.1 hx.2).1 (hg x hx.1 hx.2).1
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hd _ hx).deriv) ⟨hq,hq'⟩ ⟨hb,hb'⟩

private abbrev posZero := 𝓝[>] (0:ℝ)

private def leading (j k : ℕ) (q : ℝ) :=
  if k ≤ j then L q^(j-k) / (j-k).factorial else 0

private theorem weighted_log_limit :
    Tendsto (fun q => √q*(1+|L q|^2)) posZero (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/4)).sub
    ((to_zero.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/4))).mul_const (log 1728))
  have hs := to_zero.sqrt.add (h.pow 2)
  norm_num at hs
  refine hs.congr' (near0.mono fun q hq => ?_)
  dsimp only
  rw [L, log_div hq.1.ne' (by norm_num), sq_abs, sqrt_eq_rpow,
    show q^((1:ℝ)/2) = (q^((1:ℝ)/4))^2 by
      rw [sq, ← rpow_add hq.1]; norm_num]
  ring

private theorem sqrt_jet (i k : ℕ) (hi : i ≤ 2) (hk : k ≤ 2) :
    Tendsto (fun q => √q * jet (phi i) q k) posZero (𝓝 0) := by
  simpa only [sqrt_eq_rpow] using phi_decay i hi k hk (1/2) (by norm_num)

private theorem prod_sqrt {f g : ℝ → ℝ}
    (hf : Tendsto (fun q => √q * f q) posZero (𝓝 0))
    (hg : Tendsto (fun q => √q * g q) posZero (𝓝 0)) :
    Tendsto (fun q => q*f q*g q) posZero (𝓝 0) := by
  have h := hf.mul hg
  rw [zero_mul] at h
  exact h.congr' (near0.mono fun q hq => by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt hq.1.le, ← mul_assoc])

private theorem prod_error (i j k l : ℕ) (hi : i ≤ 2) (hj : j ≤ 2)
    (hk : k ≤ 2) (hl : l ≤ 2) :
    Tendsto (fun q => jet (phi i) q k * jet (phi j) q l - leading i k q * leading j l q)
      posZero (𝓝 0) := by
  have ha := phi_asym_jet i hi k hk
  have hb := phi_asym_jet j hj l hl
  have h₁ := (ha.mul (isBigO_refl _ _)).trans_tendsto
    (prod_sqrt weighted_log_limit (sqrt_jet j l hj hl))
  have h₂ := (hb.mul (isBigO_refl _ _)).trans_tendsto
    (prod_sqrt weighted_log_limit (sqrt_jet i k hi hk))
  have h₃ := (ha.mul hb).trans_tendsto (by
    have h := prod_sqrt weighted_log_limit weighted_log_limit
    have hh := to_zero.mul h
    rw [zero_mul] at hh
    exact hh.congr fun _ => by ring)
  have he := (h₁.add h₂).sub h₃
  rw [zero_add, sub_zero] at he
  exact he.congr fun _ => by unfold leading; ring

private theorem leading_pair (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (q : ℝ) :
    leading i 2 q * leading j 0 q - leading i 1 q * leading j 1 q +
      leading i 0 q * leading j 2 q = if i+j = 2 then (-1:ℝ)^i else 0 := by
  interval_cases i <;> interval_cases j <;> norm_num [leading, Nat.factorial]
  ring

private theorem leading_limit (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    Tendsto (fun q => jet (phi i) q 2 * jet (phi j) q 0 -
      jet (phi i) q 1 * jet (phi j) q 1 + jet (phi i) q 0 * jet (phi j) q 2)
      posZero (𝓝 (if i+j = 2 then (-1:ℝ)^i else 0)) := by
  have h (k l : ℕ) (hk : k ≤ 2 := by decide) (hl : l ≤ 2 := by decide) :=
    prod_error i j k l hi hj hk hl
  have hh := (((h 2 0).sub (h 1 1)).add (h 0 2)).add_const
    (if i+j = 2 then (-1:ℝ)^i else 0)
  rw [sub_zero, zero_add, zero_add] at hh
  exact hh.congr fun q => by rw [← leading_pair i j hi hj q]; ring

theorem pair_phi {q : ℝ} (hq : 0 < q) (hq' : q < 1) (i j : ℕ)
    (hi : i ≤ 2) (hj : j ≤ 2) :
    pair q (jet (phi i) q) (jet (phi j) q) = if i+j = 2 then (-1:ℝ)^i else 0 := by
  have hc : Tendsto (fun x => pair x (jet (phi i) x) (jet (phi j) x))
      posZero (𝓝 (pair q (jet (phi i) q) (jet (phi j) q))) :=
    tendsto_const_nhds.congr' (near0.mono fun _ hx =>
      hom_pair_const (fun _ => phi_hom i) (fun _ => phi_hom j) hq hq' hx.1 hx.2)
  have h (k l : ℕ) (hk : k ≤ 2 := by decide) (hl : l ≤ 2 := by decide) :=
    prod_sqrt (sqrt_jet i k hi hk) (sqrt_jet j l hj hl)
  have hh := (((to_zero.const_sub 1).mul (leading_limit i j hi hj)).sub
    (((h 1 0).add (h 0 1)).div_const 2)).sub ((h 0 0).const_mul (5/36))
  simp only [sub_zero, one_mul, add_zero, zero_div, mul_zero] at hh
  exact tendsto_nhds_unique hc (hh.congr fun _ => by unfold pair; ring)

end Sun518.MS
