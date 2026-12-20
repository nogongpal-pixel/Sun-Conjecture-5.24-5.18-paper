import Manuscript.LogMoments
import Manuscript.LogPhiDefs
import Manuscript.Asym

/-! # Boundary coefficients and the two branch integrands -/

noncomputable section
open Real Filter Topology Asymptotics MeasureTheory Set
namespace Sun518.MS

theorem phi_density_integrable {b t : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < t)
    (j : ℕ) (hj : j ≤ 2) :
    IntervalIntegrable (fun q => density t q * phi j q) volume 0 b :=
  phi_integrable (phi_cont j) (phi_asym j hj) hb hb' ht

theorem abg_expansion {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (j : ℕ) (hj : j ≤ 2) :
    (fun t => abg t b j - t^j) =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have h := phi_expansion (phi_cont (2-j)) (phi_asym _ (Nat.sub_le _ _)) hb hb' (Nat.sub_le _ _)
  refine (h.const_mul_left ((-1:ℝ)^j)).congr_left fun t => ?_
  rw [abg, mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj,
    Nat.sub_sub_self hj]
  norm_num

theorem Y_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * Y t q) volume 0 1 := by
  have h := phi_density_integrable zero_lt_one le_rfl ht
  have hh := ((h 0 (by decide)).add ((h 1 (by decide)).const_mul (2*t))).add
    ((h 2 (by decide)).const_mul (4*t^2))
  exact IntervalIntegrable.congr (fun q _ => by unfold Y; ring) hh

theorem X_integrable {b t : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * X t q) volume 0 b := by
  have h := phi_density_integrable hb hb' ht
  have hh := (((h 2 (by decide)).const_mul (1/(2*π^2))).add
    ((h 1 (by decide)).const_mul (2*t))).add ((h 0 (by decide)).const_mul (8*π^2*t^2))
  exact IntervalIntegrable.congr (fun q _ => by unfold X; ring) hh

theorem X_integral {b t : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < t) :
    t^3 * (∫ q in (0:ℝ)..b, density t q * X t q) =
      abg t b 0 / (2*π^2) - 2*t*abg t b 1 + 8*π^2*t^2*abg t b 2 := by
  have h := phi_density_integrable hb hb' ht
  have h₂ := (h 2 (by decide)).const_mul (1/(2*π^2))
  have h₁ := (h 1 (by decide)).const_mul (2*t)
  have h₀ := (h 0 (by decide)).const_mul (8*π^2*t^2)
  rw [show (fun q => density t q * X t q) =
    (fun q => 1/(2*π^2)*(density t q * phi 2 q) + 2*t*(density t q * phi 1 q)
      + 8*π^2*t^2*(density t q * phi 0 q)) by ext q; unfold X; ring,
    intervalIntegral.integral_add (h₂.add h₁) h₀, intervalIntegral.integral_add h₂ h₁]
  norm_num [intervalIntegral.integral_const_mul, abg]
  ring

end Sun518.MS
