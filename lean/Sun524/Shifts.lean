import Sun524.WZDefs

/-!
# Shifts of the WZ product

Both recurrences are multiplicative identities. The product itself is never
cancelled, so the identities also hold at zeros of the numerator.
-/

namespace Sun524

theorem poch_succ (a : ℝ) (m : ℕ) :
    poch a (m + 1) = poch a m * (a + m) :=
  Finset.prod_range_succ (fun j : ℕ => a + j) m

theorem poch_add (a : ℝ) (n m : ℕ) :
    poch a (n + m) = poch a n * poch (a + n) m := by
  unfold poch
  rw [Finset.prod_range_add]
  simp only [Nat.cast_add, add_assoc]

private theorem poch_one (a : ℝ) : poch a 1 = a := by
  simp [poch]

private theorem poch_three (a : ℝ) :
    poch a 3 = a * (a + 1) * (a + 2) := by
  rw [poch_succ a 2, poch_succ a 1, poch_one]
  norm_num

/-- Interchange the two blocks of a rising factorial. -/
private theorem poch_shift (a : ℝ) (n m : ℕ) (ha : poch a n ≠ 0) :
    poch (a + n) m = poch (a + m) n / poch a n * poch a m := by
  rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, ← poch_add, Nat.add_comm n m,
    poch_add, mul_comm]

theorem poch_up (a : ℝ) (m : ℕ) (ha : a ≠ 0) :
    poch (a + 1) m = (a + m) / a * poch a m := by
  simpa only [Nat.cast_one, poch_one] using
    poch_shift a 1 m (by rwa [poch_one])

theorem poch_down (a : ℝ) (m : ℕ) (ha : a + m ≠ 0) :
    poch a m = a / (a + m) * poch (a + 1) m := by
  rw [div_mul_eq_mul_div, eq_div_iff ha, ← poch_succ, Nat.add_comm m 1,
    poch_add, poch_one, Nat.cast_one]

/-- On the translated lattice, neither of the two sign-changing denominator
factors can vanish. -/
theorem lattice (n k : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 12) :
    2 * ((n : ℝ) + t) - 1 ≠ 0 ∧ 4 * (k : ℝ) - 2 * ((n : ℝ) + t) - 1 ≠ 0 := by
  constructor
  · cases n with
    | zero => rw [Nat.cast_zero]; linarith
    | succ n => rw [Nat.cast_succ]; linarith [show 0 ≤ (n : ℝ) by positivity]
  · rcases le_or_gt (2 * k) n with h | h
    · have hk : 2 * (k : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · have hk : (n : ℝ) + 1 ≤ 2 * k := by exact_mod_cast Nat.succ_le_of_lt h
      linarith

/-- Extending the product in the summation variable. -/
theorem W_succ_all (x : ℝ) (k : ℕ) :
    W x (k + 1) = u x k * W x k := by
  unfold W u
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  simp only [poch_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [show 1/2 - x + (2 * (k : ℝ) + 1) = 2*k + 3/2 - x by ring,
    show 1/2 - x + 2 * (k : ℝ) = 2*k + 1/2 - x by ring,
    show 1/2 + 3*x + (2 * (k : ℝ) + 1) = 2*k + 3/2 + 3*x by ring,
    show 1/2 + 3*x + 2 * (k : ℝ) = 2*k + 1/2 + 3*x by ring,
    show x + 1/2 + (k : ℝ) = k + x + 1/2 by ring,
    show x - 1/2 + (k : ℝ) = k + x - 1/2 by ring,
    show 1 + 1/2 + (k : ℝ) = k + 1 + 1/2 by ring,
    show 1/2 + (k : ℝ) = k + 1/2 by ring]
  simp only [div_eq_mul_inv, mul_inv, mul_pow]
  ac_rfl

theorem W_succ (x : ℝ) (k : ℕ) (_hx : 0 < x) :
    W x (k + 1) = u x k * W x k :=
  W_succ_all x k

private theorem combine_shifts (a b c d e f g h i j k l : ℝ) :
    a * b / (c / d * e) * ((f / g * h * (i / j * k)) / l)^2 =
      a * d / c * ((f * i) / (g * j))^2 * (b / e * ((h * k) / l)^2) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Moving to the next row shifts the first two parameters by -1 and +3,
and the parameters of the squared numerator each by +1. -/
theorem W_shift (x : ℝ) (k : ℕ) (hx : 0 < x) (ha : 2*x-1 ≠ 0)
    (hb : 4*(k:ℝ)-2*x-1 ≠ 0) : W (x + 1) k = v x k * W x k := by
  have hnum := poch_down (-x-1/2) (2*k) (by push_cast; intro h; apply hb; linarith)
  rw [show -x-1/2+1 = 1/2-x by ring, Nat.cast_mul, Nat.cast_ofNat,
    show -x-1/2+2*(k:ℝ) = 2*k-x-1/2 by ring] at hnum
  have hden := poch_shift (1/2+3*x) 3 (2*k) (by rw [poch_three]; positivity)
  simp only [Nat.cast_ofNat, Nat.cast_mul, poch_three] at hden
  rw [show 1/2+3*x+2*(k:ℝ)+2 = 2*k+3*x+5/2 by ring,
    show 1/2+3*x+2*(k:ℝ)+1 = 2*k+3*x+3/2 by ring,
    show 1/2+3*x+2*(k:ℝ) = 2*k+3*x+1/2 by ring,
    show 1/2+3*x+2 = 3*x+5/2 by ring, show 1/2+3*x+1 = 3*x+3/2 by ring] at hden
  unfold W v
  rw [show 1/2-(x+1) = -x-1/2 by ring, hnum,
    show 1/2+3*(x+1) = 1/2+3*x+3 by ring, hden,
    show x+1+1/2 = x+1/2+1 by ring, poch_up (x+1/2) k (by positivity),
    show x+1-1/2 = x-1/2+1 by ring, poch_up (x-1/2) k (by intro h; apply ha; linarith),
    show x+1/2+(k:ℝ) = k+x+1/2 by ring, show x-1/2+(k:ℝ) = k+x-1/2 by ring,
    show 1/2+3*x = 3*x+1/2 by ring]
  exact combine_shifts _ _ _ _ _ _ _ _ _ _ _ _

end Sun524
