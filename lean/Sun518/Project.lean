import Sun518.Schwarz
import Sun518.FluxCont
import Sun518.Beta

/-! # Projecting the rectangular identity at six positive shifts -/
noncomputable section
open Filter Topology Asymptotics
namespace Sun518

abbrev Index := ℝ × ℕ × ℝ
abbrev Vanish (n : ℕ) (f : Index → ℝ) : Prop :=
  f =O[rays] (fun a => a.1^n)

theorem rays_fst : Tendsto Prod.fst rays (𝓝[>] (0:ℝ)) :=
  tendsto_fst.mono_left curry_le_prod

theorem pass_mesh {F : Index → ℝ} {f : ℝ → ℝ} {n : ℕ} (hb : Vanish n F)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun z => F (t,z)) mesh (𝓝 (f t))) :
    f =O[𝓝[>] (0:ℝ)] (fun t => t^n) := by
  obtain ⟨C,hC⟩ := hb.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [h, eventually_curry_iff.mp hC] with t ht ht'
  exact le_of_tendsto ht.norm ht'

theorem mul_J (hJ : J =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)))
    {n : ℕ} {F : Index → ℝ} (hf : Vanish n F) :
    Vanish n (fun a => J a.1 * F a) :=
  ((hJ.comp_tendsto rays_fst).mul hf).congr (fun _ => rfl) (fun _ => one_mul _)

theorem mul_cube {n : ℕ} {F : Index → ℝ} (hf : Vanish n F) :
    Vanish (3+n) (fun a => a.1^3 * F a) :=
  ((isBigO_refl (fun a : Index => a.1^3) rays).mul hf).congr
    (fun _ => rfl) (fun _ => (pow_add _ _ _).symm)

theorem vanish_lower {n m : ℕ} {F : Index → ℝ} (hf : Vanish n F) (h : m < n) :
    Vanish m F :=
  hf.trans (((isLittleO_pow_pow (𝕜 := ℝ) h).mono nhdsWithin_le_nhds).isBigO.comp_tendsto rays_fst)

theorem cancel_pow {j : ℕ} {f : ℝ → ℝ}
    (h : (fun t => t^j * f t) =O[𝓝[>] (0:ℝ)] (fun t => t^(3+j))) :
    f =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  obtain ⟨c,hc⟩ := h.bound
  apply IsBigO.of_bound c
  filter_upwards [hc, self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < ‖t^j‖ := norm_pos_iff.mpr (pow_ne_zero j (Set.mem_Ioi.mp ht').ne')
  rw [norm_mul, mul_comm, pow_add, norm_mul, ← mul_assoc, mul_le_mul_iff_left₀ hp] at ht
  exact ht

def boxRes (s t : ℝ) (z : ℕ × ℝ) :=
  J t*(edge s t - (4*s^2-2*s*t+t^2)+s^3*CX s t z + t^3*IX s t z) -
    (edge s 0-4*s^2+s^3*CX s 0 z)

def Z (j : ℕ) (t : ℝ) (z : ℕ × ℝ) := proj (wt j) (fun s => boxRes s t z) t
def W (j : ℕ) (t : ℝ) (z : ℕ × ℝ) := proj (wt j) (fun s => IX s t z) t
def cw (j : ℕ) (i : Fin 6) := wt j i * pt i ^ 3
def Y (j : ℕ) (t v : ℝ) (z : ℕ × ℝ) := proj (cw j) (fun s => CX s v z) t
def pol (j : ℕ) (t v : ℝ) :=
  4*(if j=2 then 1 else 0)*t^2 - 2*(if j=1 then 1 else 0)*t*v +
    (if j=0 then 1 else 0)*v^2

theorem cancels_cw (j : ℕ) (hj : j ≤ 2) : Cancels 3 (cw j) := by
  intro k hk
  simpa only [cw, mul_assoc, ← pow_add, if_neg (show j ≠ 3 + k by omega)] using
    wt_pow j (3+k) hj (by omega)

theorem cancels_wt (j : ℕ) (hj : j ≤ 2) : Cancels j (wt j) := by
  intro k hk
  simpa only [if_neg (show j ≠ k by omega)] using wt_pow j k hj (by omega)

def total (i : Fin 6) := wt 0 i + wt 1 i + wt 2 i - (if i = 0 then 1 else 0)
theorem cancels_total : Cancels 3 total := by
  intro k hk
  simp only [total, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    wt_pow 0 k (by decide) (by omega), wt_pow 1 k (by decide) (by omega),
    wt_pow 2 k (by decide) (by omega)]
  have hk' : k ∈ Finset.range 3 := Finset.mem_range.mpr hk
  fin_cases hk' <;> norm_num [ite_mul, pt]


def leftFlux (s t : ℝ) (z : ℕ × ℝ) : ℝ :=
  edge s t - (4*s^2-2*s*t+t^2)+s^3*CX s t z

theorem left_proj (j : ℕ) (hj : j ≤ 2) (t v : ℝ) (z : ℕ × ℝ) :
    proj (wt j) (fun s => leftFlux s v z) t =
      proj (wt j) (fun s => edge s v) t - pol j t v + t^3 * Y j t v z := by
  have h0 := wt_pow j 0 hj (by decide)
  have h1 := wt_pow j 1 hj (by decide)
  have h2 := wt_pow j 2 hj (by decide)
  simp only [pow_zero, mul_one] at h0
  simp only [pow_one] at h1
  unfold Y proj leftFlux pol cw
  rw [← h0, ← h1, ← h2]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Z_eq (j : ℕ) (hj : j ≤ 2) (t : ℝ) (z : ℕ × ℝ) :
    Z j t z =
      J t * (proj (wt j) (fun s => edge s t) t - pol j t t + t^3 * Y j t t z + t^3 * W j t z) -
        (proj (wt j) (fun s => edge s 0) t - pol j t 0 + t^3 * Y j t 0 z) := by
  rw [← left_proj j hj, ← left_proj j hj]
  unfold Z W proj boxRes leftFlux
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem total_eq (t : ℝ) (z : ℕ × ℝ) :
    proj total (fun s => IX s t z) t = W 0 t z + W 1 t z + W 2 t z - IX t t z := by
  simp [proj, total, W, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, pt]

def D (j : ℕ) (t : ℝ) :=
  J t * (t^j * e j t - pol j t t) - (t^j * e j 0 - pol j t 0)

def resid (j : ℕ) (a : Index) :=
  D j a.1 + J a.1 * a.1^3 * W j a.1 a.2 - Z j a.1 a.2

end Sun518
