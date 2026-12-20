import Sun524.StirlingDefs
import Sun524.ProfileDefs
import Sun524.Peak

/-! # Uniform domination for the rescaled rows
We use one estimate near the saddle and a second estimate for the entire
half-line. The majorizing function is integrable and independent of the mesh.
-/
open Filter Topology Real
namespace Sun524

/-- Section 3, the second inequality in the global Stirling bound,
multiplied by the positive factor √x (k+1)². -/
def GlobalStirling : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    |√x * F x k| * ((k:ℝ)+1)^2 ≤ K * x^2 * exp (x * rate ((k:ℝ)/x))

private theorem quadratic
    (hp : ∃ h : ℝ → ℝ, ContinuousAt h alpha ∧ h alpha = -12 ∧
      ∀ᶠ a in 𝓝 alpha, rate a = (a-alpha)^2 * h a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a-alpha| < δ → rate a ≤ -(a-alpha)^2 :=
  let ⟨h,hc,hv,he⟩ := hp
  have hn := hc.eventually (gt_mem_nhds (show h alpha < -1 by linarith))
  let ⟨δ, hd, he'⟩ := Metric.eventually_nhds_iff.mp (he.and hn)
  ⟨δ, hd, fun a ha =>
    let ⟨heq, hneg⟩ := he' (y := a) (by rwa [Real.dist_eq])
    heq.trans_le (by simpa only [mul_neg, mul_one] using
      mul_le_mul_of_nonneg_left hneg.le (sq_nonneg (a-alpha)))⟩

private theorem decay {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x^4 * exp (-(c*x)) ≤ 1 :=
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.const_mul_atTop hc)
  (ht.eventually (gt_mem_nhds (show 0 < c^4 by positivity))).mono fun x hx =>
    have h : (c*x)^4 * exp (-(c*x)) < c^4 := hx
    le_of_mul_le_mul_left (by simpa only [mul_pow, mul_assoc, mul_one] using h.le)
      (show 0 < c^4 by positivity)

private theorem cell_near {x y k : ℝ} (hx : 1 ≤ x)
    (hl : k ≤ alpha*x+y*√x) (hu : alpha*x+y*√x < k+1) :
    1 + y^2 ≤ 3 * (x * (k/x-alpha)^2 + 1) :=
  have hx' : 0 < x := by linarith
  have he : (alpha*x+y*√x-k)^2 ≤ 1 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]
  have hsq : (y*√x)^2 = y^2*x := by rw [mul_pow, sq_sqrt hx'.le]
  have hk : (k-alpha*x)^2 = x*(x*(k/x-alpha)^2) :=
    by field_simp
  have hh : (y*√x)^2 ≤ 2*(k-alpha*x)^2 + 2 :=
    by linarith only [sq_nonneg (y*√x-2*(k-alpha*x)), he]
  le_of_mul_le_mul_left
    (by linarith only [hx, hsq, hk, hh, sq_nonneg (k-alpha*x)]) hx'

private theorem cell_far {x y k : ℝ} (hx : 1 ≤ x) (hk : 0 ≤ k)
    (hl : k ≤ alpha*x+y*√x) (hu : alpha*x+y*√x < k+1) :
    1 + y^2 ≤ 2*x^2*(k+1)^2 :=
  have hx' : 0 < x := by linarith
  have hka : 1 ≤ x*(k+1) := by nlinarith
  have hy : |y*√x| ≤ x*(k+1) :=
    abs_le.mpr ⟨by nlinarith [alpha_lt_half], by nlinarith [alpha_pos]⟩
  have hb : (y*√x)^2 ≤ (x*(k+1))^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hsq : (y*√x)^2 = y^2*x := by rw [mul_pow, sq_sqrt hx'.le]
  by nlinarith only [hb, hsq, mul_le_mul_of_nonneg_left hx (sq_nonneg y),
    one_le_pow₀ hka (n := 2)]

private theorem near_bound {x y k K a v : ℝ} (hx : 1 ≤ x)
    (hl : k ≤ alpha*x+y*√x) (hu : alpha*x+y*√x < k+1)
    (hq : rate (k/x) ≤ -(k/x-alpha)^2)
    (he : v = exp (x * rate (k/x)) * a) (ha : |a| ≤ K) :
    |v| * (1+y^2) ≤ 3*K :=
  let d := x * (k/x-alpha)^2
  have hx' : 0 < x := by linarith
  have hk : 0 ≤ K := (abs_nonneg a).trans ha
  have hv : |v| ≤ exp (-d) * K := by
    rw [he, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr (by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left hq hx'.le)) ha (abs_nonneg _) (exp_pos _).le
  have hy : 1 + y^2 ≤ 3 * exp d :=
    (cell_near hx hl hu).trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num))
  calc
    _ ≤ exp (-d) * K * (3 * exp d) :=
      mul_le_mul hv hy (by positivity) (by positivity)
    _ = 3*K := by rw [exp_neg]; field_simp

private theorem far_bound {x y k K c v : ℝ} (hx : 1 ≤ x) (hk : 0 ≤ k) (hK : 0 < K)
    (hl : k ≤ alpha*x+y*√x) (hu : alpha*x+y*√x < k+1)
    (he : x^4 * exp (-(c*x)) ≤ 1) (hg : rate (k/x) ≤ -c)
    (hv : |v| * (k+1)^2 ≤ K*x^2 * exp (x * rate (k/x))) :
    |v| * (1+y^2) ≤ 2*K :=
  have hx' : 0 < x := by linarith
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show x * rate (k/x) ≤ -(c*x) by nlinarith)) (by positivity))
  calc
    _ ≤ |v| * (2*x^2*(k+1)^2) :=
      mul_le_mul_of_nonneg_left (cell_far hx hk hl hu) (abs_nonneg _)
    _ = |v| * (k+1)^2 * (2*x^2) := by ring
    _ ≤ K*x^2 * exp (-(c*x)) * (2*x^2) := mul_le_mul_of_nonneg_right hv' (by positivity)
    _ = 2*K * (x^4 * exp (-(c*x))) := by ring
    _ ≤ 2*K := mul_le_of_le_one_right (by positivity) he


theorem dominated_profile (hl : LocalStirling) (hg : GlobalStirling) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, |profile alpha x y| ≤ K / (1 + y^2) :=
  let ⟨δ,B,a,hd,hb,hnear,_⟩ := hl
  let ⟨A,ha,hfar⟩ := hg
  let ⟨ε,he,hq⟩ := quadratic peak_taylor
  let ⟨c,hc,hgap⟩ := rate_gap (lt_min hd he)
  ⟨3*B+2*A, ((eventually_ge_atTop (1:ℝ)).and (hnear.and (hfar.and (decay hc)))).mono
    fun x h y =>
      let ⟨hx,hn,hf,he'⟩ := h
      let k := ⌊alpha*x+y*√x⌋₊
      have hx' : 0 < x := by linarith
      have hpos : 0 < 1 + y^2 := by positivity
      have hk : 0 ≤ (k:ℝ) := by positivity
      have hu : alpha*x+y*√x < (k:ℝ)+1 := Nat.lt_floor_add_one _
      if h0 : 0 ≤ alpha*x+y*√x then
        have hlow : (k:ℝ) ≤ alpha*x+y*√x := Nat.floor_le h0
        have hbnd : |√x * F x k| * (1+y^2) ≤ 3*B+2*A :=
          if hd' : |(k:ℝ)/x-alpha| < min δ ε then
            let ⟨heq, hle⟩ := hn k (lt_min_iff.mp hd').1
            (near_bound hx hlow hu (hq _ (lt_min_iff.mp hd').2) heq hle).trans
              (le_add_of_nonneg_right (by positivity))
          else
            (far_bound hx hk ha hlow hu he'
              (hgap _ (by positivity) (not_lt.mp hd')) (hf k)).trans
                (le_add_of_nonneg_left (by positivity))
        by simpa only [profile, if_pos h0] using (le_div_iff₀ hpos).mpr hbnd
      else by simp only [profile, if_neg h0, abs_zero]; positivity⟩

end Sun524
