import Manuscript.PullPair

/-! # The differential certificate for R from Green's identity

Strip the factors `r(h)^x p(h)^y` from the pairing of monomials. The resulting
regular rational formula extends the derivative through the turning point. -/

noncomputable section
open Filter Topology Real
namespace Sun518.MS

private theorem power_jet (x : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    jet (fun z => z^x) q n = x^n * q^x := by
  induction n generalizing q
  · simp [jet]
  rename_i n ih
  have hd := ((Real.hasDerivAt_rpow_const (p := x) (.inl hq.ne')).const_mul (x^n)).congr_of_eventuallyEq
    (f₁ := theta^[n] (fun y => y^x)) ((eventually_gt_nhds hq).mono (fun _ hz => ih hz))
  rw [jet, Function.iterate_succ_apply', theta, hd.deriv, rpow_sub_one hq.ne', pow_succ]
  field_simp

private theorem power_regular (x : ℝ) {q : ℝ} (hq : 0 < q) :
    Regular (fun z => z^x) q :=
  fun i _ => (((Real.hasDerivAt_rpow_const (p := x) (.inl hq.ne')).const_mul (x^i)).congr_of_eventuallyEq
    (f₁ := theta^[i] (fun z => z^x)) ((eventually_gt_nhds hq).mono
      (fun _ hz => power_jet x hz i))).differentiableAt

private theorem power_op (x : ℝ) {q : ℝ} (hq : 0 < q) :
    op q (jet (fun z => z^x) q) = (x^3 - q * A x) * q^x := by
  simp only [op, power_jet x hq, A]
  ring

private theorem pairing_powers (x y h : ℝ) (hh : 64 ≤ h) (hn : h ≠ 512) :
    pair (p h) (pull h (jet (fun z => z^x) (r h))) (jet (fun z => z^y) (p h)) =
      (r h ^ x * p h ^ y) * R h x y := by
  rw [R_pair h x y hh hn]
  have hs (i : ℕ) (hi : i ≤ 2 := by decide) :
      pull h (jet (fun z => z^x) (r h)) i = r h ^ x * pull h (fun j => x^j) i := by
    interval_cases i <;> simp only [pull, pull0, pull1, pull2, power_jet x (r_pos h hh)] <;> ring
  simp only [pair, hs 0, hs 1, hs 2, power_jet y (p_pos h hh)]
  ring

private theorem R_on_branch (h x y : ℝ) (hh : 64 < h) (hn : h ≠ 512)
    (hd : DifferentiableAt ℝ (fun s => R s x y) h) :
    deriv (fun s => R s x y) h =
      4*lr h/M h*(x^3-r h*A x) + M h*lp h*(y^3-p h*A y) - (x*lr h+y*lp h)*R h x y := by
  have hr := r_pos h hh.le
  have hp := p_pos h hh.le
  have hg := pull_pair_deriv hh.le hn (power_regular x hr) (power_regular y hp)
  rw [power_op x hr, power_op y hp] at hg
  have dg := hg.congr_of_eventuallyEq (f₁ := fun s => (r s^x * p s^y) * R s x y) (by
    filter_upwards [eventually_gt_nhds hh, eventually_ne_nhds hn] with s hs he
    exact (pairing_powers x y s hs.le he).symm)
  have dr := (Real.hasDerivAt_rpow_const (p := x) (.inl hr.ne')).comp h (r_deriv h hh.le)
  have dp := (Real.hasDerivAt_rpow_const (p := y) (.inl hp.ne')).comp h (p_deriv h hh.le)
  have eq := (((dr.fun_mul dp).fun_mul hd.hasDerivAt).unique dg)
  simp only [Function.comp_apply, rpow_sub_one hr.ne', rpow_sub_one hp.ne'] at eq
  apply mul_left_cancel₀ (mul_ne_zero (rpow_pos_of_pos hr x).ne' (rpow_pos_of_pos hp y).ne')
  rw [mul_mul_mul_comm x _ (lr h), mul_mul_mul_comm y _ (lp h),
    div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hp.ne'] at eq
  linear_combination eq

private theorem R_smooth (x y h : ℝ) (hh : 64 ≤ h) :
    ContDiffAt ℝ 1 (fun s => R s x y) h := by
  have h₀ : 0 < h := by linarith
  unfold R Rnum M
  fun_prop (disch := positivity)

/-- Green's identity on both branches, extended by continuity of the two
sides of the derivative formula to `h = 64` and `h = 512`. -/
theorem R_green (h x y : ℝ) (hh : 64 ≤ h) :
    HasDerivAt (fun s => R s x y)
      (4*lr h/M h*(x^3-r h*A x) + M h*lp h*(y^3-p h*A y) - (x*lr h+y*lp h)*R h x y) h := by
  have h₀ : 0 < h := by linarith
  have hd := R_smooth x y h hh
  have hc : ContinuousAt (deriv (fun s => R s x y)) h :=
    (hd.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply (continuousAt_const (y := (1:ℝ)))
  have hr : ContinuousAt (fun s => 4*lr s/M s*(x^3-r s*A x) + M s*lp s*(y^3-p s*A y) -
      (x*lr s+y*lp s)*R s x y) h := by
    have hM := (M_deriv h hh).continuousAt
    have hm := M_pos h hh
    have hR := hd.continuousAt
    unfold lr lp r p
    fun_prop (disch := positivity)
  refine (hd.differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
  refine tendsto_nhds_unique ((hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi h))).congr' ?_) (hr.tendsto.mono_left nhdsWithin_le_nhds)
  have hn : ∀ᶠ s in 𝓝[>] h, s ≠ (512:ℝ) := by
    by_cases he : h = 512
    · subst h
      exact Eventually.mono self_mem_nhdsWithin fun s hs => ne_of_gt hs
    exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn] with s hs hs'
  have hl := hh.trans_lt (show h < s from hs)
  exact R_on_branch s x y hl hs' ((R_smooth x y s hl.le).differentiableAt (by simp))

end Sun518.MS
