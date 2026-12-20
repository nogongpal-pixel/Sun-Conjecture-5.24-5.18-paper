import Manuscript.Match
import Manuscript.PullMatrix

/-! # Matching a shifted solution with the homogeneous frame

The inverse pairing matrix gives the three coefficients at any ordinary
point. Section 6 uses the common point u.
-/

noncomputable section
open Filter Topology Asymptotics
namespace Sun518.MS

theorem matched (t b : ℝ) (ht : 0 < t) (hb : 0 < b) (hb' : b < 1) (k : ℕ) (hk : k ≤ 2) :
    jet (F t) b k = abg t b 0 * jet (phi 0) b k + abg t b 1 * jet (phi 1) b k +
      abg t b 2 * jet (phi 2) b k := by
  rw [reconstruct hb hb' (jet (F t) b) k hk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    match_pair t b ht hb hb' 0 (by decide), match_pair t b ht hb hb' 1 (by decide),
    match_pair t b ht hb hb' 2 (by decide)]

end Sun518.MS
