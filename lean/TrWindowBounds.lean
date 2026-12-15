import TrBase

/-! Elementary bounds used in the verification of the construction windows.
All powers and finite sums are over the reals. -/

namespace Transition.Window

noncomputable section

def loss (r : ℕ) (R l : ℝ) : ℝ := ((r : ℝ) + 1) * R - l

def value (g R l : ℝ) (r : ℕ) : ℝ := cap g (g - loss r R l) r

theorem geom_succ (x : ℝ) (n : ℕ) : geom x (n+1) = geom x n + x^n :=
  Finset.sum_range_succ _ _

theorem geom_mul (x y : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j * y) = geom x n * y := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, geom_succ, add_mul]

theorem geom_sub (x : ℝ) (n : ℕ) : geom x n * (x-1) = x^n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ, add_mul, ih, pow_succ]
    ring

theorem value_gap (g R l : ℝ) (r : ℕ) :
    geom g (r+2) - value g R l r = (1 + loss r R l) * g^r := by
  unfold value cap
  rw [geom_succ, geom_succ, pow_succ]
  ring

theorem bernoulli {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    1 + (q : ℝ) * (x - 1) ≤ x^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, pow_succ]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sq_nonneg (x-1))
    linarith only [h, mul_le_mul_of_nonneg_right ih hx]

/-- Crossing the join, q counts how far the penultimate entry is beyond it. -/
theorem join_excess {g R l : ℝ} {r h q : ℕ}
    (hr : h+q = r) (hg : 1 ≤ g) (hd : 0 ≤ loss r R l) :
    (q : ℝ) * ((g-(2-R-l)) + (g-1)*loss r R l) ≤
      (1+loss r R l) * g^q - (((h : ℝ)+1)*R + ((q : ℝ)+1)*(1-l)) := by
  have hb := mul_le_mul_of_nonneg_left (bernoulli (by linarith : 0 ≤ g) q)
    (show 0 ≤ 1 + loss r R l by linarith)
  subst r
  unfold loss at *
  rw [Nat.cast_add] at hb ⊢
  linarith only [hb]

theorem join_left {g R l : ℝ} {r h q : ℕ} (hr : h+q = r) (hq : 0 < q)
    (hg : 1 ≤ g) (hR : 0 ≤ R) (hl : l < 1/2) (hδ : 2-R-l ≤ g)
    (hsmall : ((r : ℝ)+2)*R*g^r ≤ 1) :
    0 < ((h : ℝ)+1)*R + ((q : ℝ)+1)*(1-l) +
      (g - loss r R l - 2) * g^q := by
  have hqr : q ≤ r := by omega
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hqr)
    (show 0 ≤ ((r : ℝ)+2)*R by positivity)
  have h2 := mul_nonneg (sub_nonneg.mpr hδ) (show 0 ≤ g^q by positivity)
  have h3 := mul_nonneg (show 0 ≤ (q : ℝ)-1 by linarith) (show 0 ≤ 1-l by linarith)
  have h4 : 0 ≤ ((h : ℝ)+1)*R := by positivity
  unfold loss
  linarith only [h1,h2,h3,h4,hsmall,hl]

theorem interior_growth {g : ℝ} (hg : 15/8 ≤ g) {r : ℕ} (hr : 0 < r) :
    (r : ℝ) + 2 < 7/8 * g^(r+1) := by
  cases r with
  | zero => omega
  | succ n =>
    clear hr
    induction n with
    | zero =>
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15/8) hg 2
      norm_num at h ⊢
      linarith only [h]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, Nat.cast_succ]
      have h := mul_lt_mul_of_pos_right ih (by linarith : 0 < g)
      have h' := mul_le_mul_of_nonneg_left hg
        (show 0 ≤ (↑(n+1) : ℝ) + 2 by positivity)
      push_cast at h h' ⊢
      linarith only [h, h', Nat.cast_nonneg (α := ℝ) n]


theorem const_sum (n : ℕ) (x : ℝ) :
    (∑ _j ∈ Finset.range n, x) = (n : ℝ) * x := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem sum_scale (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.range n, f j * x) = (∑ j ∈ Finset.range n, f j) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_mul]

theorem ratio_difference {s g : ℝ} {t : ℕ}
    (hs : 0 < s) (hg : 1 < g) (ht : (g/s)^t ≤ g) :
    (t : ℝ) * (1-s/g) ≤ g-1 := by
  have hi := bernoulli (by positivity : 0 ≤ g/s) t
  have h : 1 - s/g ≤ g/s-1 := by
    have hg' : 0 < g := by linarith
    field_simp
    linarith only [sq_nonneg (g-s)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) t),hi,ht]

theorem power_difference {s g : ℝ} {t : ℕ} (hs : 0 < s) (hg : 1 < g)
    (ht : (g/s)^t ≤ g) {j n : ℕ} (hj : j ≤ n) :
    (g^j-s^j) * (t : ℝ) ≤ g^j * ((g-1)*n) := by
  have hg' : 0 < g := by linarith
  have h := bernoulli (by positivity : 0 ≤ s/g) j
  have h1 : (1 - (s/g)^j) * (t : ℝ) ≤ (g-1)*n := by
    calc
      _ ≤ ((j : ℝ) * (1-s/g)) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
      _ = ((t : ℝ) * (1-s/g)) * j := by ring
      _ ≤ (g-1)*j := mul_le_mul_of_nonneg_right (ratio_difference hs hg ht) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by linarith)
  have he : g^j * ((1 - (s/g)^j) * t) = (g^j-s^j) * (t : ℝ) := by
    rw [div_pow]
    field_simp
  rw [← he]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A finite sufficient condition in place of the uniform little-oh in the paper. -/
theorem geom_difference {s g : ℝ} {t r : ℕ} (hs : 0 < s) (hg : 1 < g)
    (ht : (g/s)^t ≤ g) (ht' : 8 * ((r : ℝ)+2) * g^2 ≤ t) :
    geom g (r+2) - geom s (r+2) ≤ 1/8 * g^r := by
  let k := r+2
  have hsum : (geom g k - geom s k) * t ≤ geom g k * ((g-1)*k) := by
    unfold geom
    rw [← Finset.sum_sub_distrib, ← sum_scale, ← sum_scale]
    exact Finset.sum_le_sum fun j hj =>
      power_difference hs hg ht (Nat.le_of_lt (Finset.mem_range.mp hj))
  rw [← mul_assoc, geom_sub] at hsum
  dsimp [k] at hsum
  have hg' : 0 < g := by linarith
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht'
  apply le_of_mul_le_mul_right _ htpos
  calc
    _ ≤ _ := hsum
    _ ≤ g^(r+2) * ((↑(r+2)) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1/8 * g^r * (8 * ((r : ℝ)+2) * g^2) := by
      rw [pow_add]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)

theorem middle_gap {s g R l : ℝ} {t r : ℕ} (hs : 0 < s) (hg : 1 < g)
    (ht : (g/s)^t ≤ g) (ht' : 8 * ((r : ℝ)+2) * g^2 ≤ t)
    (hd : 0 ≤ loss r R l) : 7/8 * g^r ≤ geom s (r+2) - value g R l r := by
  linarith only [geom_difference hs hg ht ht', value_gap g R l r,
    mul_nonneg hd (show 0 ≤ g^r by positivity)]

end
end Transition.Window
