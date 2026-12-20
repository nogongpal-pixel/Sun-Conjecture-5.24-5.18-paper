import Manuscript.Small
import Manuscript.PullPhi

/-! # Decay of the homogeneous solutions at the logarithmic endpoint -/

open Filter Topology Real
namespace Sun518.MS

private def Decay (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun q => q^t * f q) (𝓝[>] 0) (𝓝 0)

private theorem Decay.of_limit {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 c)) : Decay f :=
  fun t ht => by simpa [zero_rpow ht.ne'] using (to_zero.rpow_const (Or.inr ht.le)).mul h

private theorem Decay.congr {f g : ℝ → ℝ} (hf : Decay f) (he : g =ᶠ[𝓝[>] 0] f) : Decay g :=
  fun t ht => (hf t ht).congr' (he.mono fun _ h => congrArg (_ * ·) h.symm)

private theorem Decay.add {f g : ℝ → ℝ} (hf : Decay f) (hg : Decay g) :
    Decay fun q => f q + g q :=
  fun t ht => by simpa [mul_add] using (hf t ht).add (hg t ht)

private theorem Decay.mul {f g : ℝ → ℝ} (hf : Decay f) (hg : Decay g) :
    Decay fun q => f q * g q := by
  intro t ht
  have h := (hf _ (half_pos ht)).mul (hg _ (half_pos ht))
  rw [zero_mul] at h
  exact h.congr' (near0.mono fun q hq => by
    rw [mul_mul_mul_comm, ← rpow_add hq.1, add_halves])

private theorem Decay.const_mul {f : ℝ → ℝ} (hf : Decay f) (c : ℝ) :
    Decay fun q => c * f q := (Decay.of_limit tendsto_const_nhds).mul hf

private theorem Decay.second {f : ℝ → ℝ} (hf : Decay f) (hd : Decay (theta f))
    (he : ∀ q : ℝ, 0 < q → q < 1 → Second f q) : Decay (theta (theta f)) := by
  have h := Decay.of_limit (to_zero.div (to_zero.const_sub 1) (by norm_num))
  refine (h.mul ((hd.const_mul (1/2)).add (hf.const_mul (5/144)))).congr
    (near0.mono fun q hq => ?_)
  simp only [Pi.div_apply, div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr hq.2).ne',
    mul_comm _ (1-q), (he q hq.1 hq.2).2.2]
  ring

private def Two (f : ℝ → ℝ) : Prop :=
  (∀ q : ℝ, 0 < q → q < 1 → Second f q) ∧ Decay f ∧ Decay (theta f)

private theorem two_G : Two G :=
  ⟨G_second, Decay.of_limit G_limit, Decay.of_limit (to_zero.mul Gd_limit)⟩

private theorem two_Z : Two Z := by
  refine ⟨Z_second, fun t ht => ?_, Decay.of_limit thetaZ_limit⟩
  have h := (tendsto_log_mul_rpow_nhdsGT_zero ht).mul Z_log_limit
  rw [zero_mul] at h
  exact h.congr' (near0.mono fun q hq => by field_simp [(log_neg hq.1 hq.2).ne])

private theorem decay_prod {f g : ℝ → ℝ} (a : ℝ) (hf : Two f) (hg : Two g)
    (i : ℕ) (hi : i ≤ 2) : Decay (fun q => jet (fun z => a*f z*g z) q i) := by
  have hs {f : ℝ → ℝ} (h : Two f) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) :
      ∀ᶠ y in 𝓝 q, Second f y :=
    (Eventually.mono (Ioo_mem_nhds hq.1 hq.2) fun _ hy => h.1 _ hy.1 hy.2)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact (hf.2.1.const_mul a).mul hg.2.1
  · exact (((hf.2.2.const_mul a).mul hg.2.1).add ((hf.2.1.const_mul a).mul hg.2.2)).congr
      (near0.mono fun q hq => prod_jet1 a (hf.1 q hq.1 hq.2) (hg.1 q hq.1 hq.2))
  · exact (((((hf.2.1.second hf.2.2 hf.1).const_mul a).mul hg.2.1).add
      ((hf.2.2.const_mul (2*a)).mul hg.2.2)).add
      ((hf.2.1.const_mul a).mul (hg.2.1.second hg.2.2 hg.1))).congr
      (near0.mono fun q hq => prod_jet2 a (hs hf hq) (hs hg hq))

theorem phi_decay (j : ℕ) (_hj : j ≤ 2) (i : ℕ) (hi : i ≤ 2) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun q => q^t * jet (phi j) q i) (𝓝[>] 0) (𝓝 0) := by
  rcases j with _|_|j
  · exact phi0_eq.symm ▸ decay_prod 1 two_G two_G i hi t ht
  · exact decay_prod (-2*π) two_G two_Z i hi t ht
  · exact (show phi (j+1+1) = _ from phi2_eq).symm ▸ decay_prod (2*π^2) two_Z two_Z i hi t ht

theorem jet_decay (i : ℕ) (hi : i ≤ 2) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun q => q^t * jet delta q i) (𝓝[>] 0) (𝓝 0) := by
  have hp (j : ℕ) (hj : j ≤ 2) : Decay (fun q => jet (phi j) q i) := phi_decay j hj i hi
  have hd := ((hp 2 le_rfl).const_mul (1/(2*π^2))).add ((hp 0 (by decide)).const_mul (-1))
  have he : delta = fun q => 1/(2*π^2)*phi 2 q + (-1)*phi 0 q := by
    funext q
    simp [delta, phi, sub_eq_add_neg]
    field_simp
  rw [he]
  exact (hd.congr (near0.mono fun q hq => jet_linear _ _
    ((phi_hom_near 2 hq.1 hq.2).mono fun _ h => h.1)
    ((phi_hom_near 0 hq.1 hq.2).mono fun _ h => h.1) i (by omega))) t ht

end Sun518.MS
