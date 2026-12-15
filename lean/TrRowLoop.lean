import TrRowCount
import TrInterlaceWalk

/-!
# Scaling a finite sequence of legal moves

Only the finite sequence is supplied. The entry and exit switch bounds
give the cyclic switch, including the case of ties. Coordinates outside
the system are extended by zero to match the ambient natural index type.
-/

namespace Transition.Window

noncomputable section

open Finset

def lowSum (m : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range m, x i
def highSum (m k : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range k, x (m+i)

def InBand (m k : ℕ) (a g : ℝ) (x : ℕ → ℝ) : Prop :=
  a * lowSum m x ≤ highSum m k x ∧ highSum m k x ≤ a*g*lowSum m x

structure Circuit (n w : ℕ) (L : ℝ) (X : ℕ → ℕ → ℝ) (j : ℕ → ℕ) : Prop where
  length : 0 < w
  dilation : 1 < L
  scale : ∀ i, i < n → X w i = L*X 0 i
  legs : ∀ t, t < w → Leg n (X t) (X (t+1)) (j t)
  pos : ∀ i, i < n → 0 < X 0 i
  switch : ∀ t, t+1 < w → X (t+1) (j (t+1)) ≤ X (t+1) (j t)
  seam : X w (j 0) ≤ X w (j (w-1))

namespace Circuit

variable {n w m k i t : ℕ} {a g L : ℝ} {X : ℕ → ℕ → ℝ} {j : ℕ → ℕ}

def row (n w : ℕ) (L : ℝ) (X : ℕ → ℕ → ℝ) (t i : ℕ) : ℝ :=
  if i < n then L^(t/w) * X (t%w) i else 0

variable (c : Circuit n w L X j)
include c

theorem small (ht : t < w) (hi : i < n) :
    row n w L X t i = X t i := by
  have _h := c.length
  simp [row, hi, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

theorem shift (t i : ℕ) : row n w L X (t+w) i = L*row n w L X t i := by
  unfold row
  rw [Nat.add_div_right t c.length, Nat.add_mod_right, pow_succ]
  split <;> ring

theorem stop (ht : t ≤ w) (hi : i < n) :
    row n w L X t i = X t i := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [c.scale _ hi, ← c.small c.length hi, ← c.shift 0, Nat.zero_add]
  exact c.small h hi

theorem active (t : ℕ) (hi : i < n) :
    row n w L X (t+1) i = L^(t/w) * X (t%w+1) i := by
  have hw := c.length
  have he : t+1 = (t%w+1)+w*(t/w) := by have := Nat.mod_add_div t w; omega
  have hs := c.stop (show t%w+1 ≤ w from Nat.mod_lt t hw) hi
  unfold row at hs ⊢
  rw [ite_eq_left hi] at hs
  rw [ite_eq_left hi, he, Nat.add_mul_div_left _ _ hw, Nat.add_mul_mod_self_left,
    pow_add, ← hs]
  ring

theorem positive (ht : t < w) (hi : i < n) : 0 < X t i := by
  induction t with
  | zero => exact c.pos _ hi
  | succ t ih => exact (ih (by omega)).trans_le ((c.legs _ (by omega : t < w)).mono _)

theorem tie_row (t : ℕ) (up : j (t%w) < j ((t+1)%w)) :
    row n w L X (t+1) (j (t%w)) = row n w L X (t+1) (j ((t+1)%w)) := by
  have ht := Nat.mod_lt t c.length
  have ht' := Nat.mod_lt (t+1) c.length
  have h := c.legs _ ht
  have h' := c.legs _ ht'
  rw [c.active t h.rank, c.active t h'.rank]
  congr 1
  apply le_antisymm (h.stop _ _ up.le h'.rank)
  have he : (t+1)%w = (t%w+1)%w := by
    conv => lhs; rw [Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
  rw [he]
  by_cases hu : t%w+1 < w
  · rw [Nat.mod_eq_of_lt hu]
    exact c.switch _ hu
  have hz : t%w+1 = w := by omega
  rw [hz, Nat.mod_self]
  simpa only [show t%w = w-1 by omega] using c.seam

def path : Row.Path n where
  X := row n w L X
  j t := j (t%w)
  rank t := (c.legs _ (Nat.mod_lt t c.length)).rank
  pos t i hi := by
    rw [row, ite_eq_left hi]
    exact mul_pos (pow_pos (lt_trans zero_lt_one c.dilation) _)
      (c.positive (Nat.mod_lt t c.length) hi)
  ordered t i l hil hl := by
    rw [row, row, ite_eq_left hl, ite_eq_left (show i < n by omega)]
    exact mul_le_mul_of_nonneg_left
      ((c.legs _ (Nat.mod_lt t c.length)).start _ _ hil hl)
      (pow_nonneg (lt_trans zero_lt_one c.dilation).le _)
  active t := by
    have h := c.legs _ (Nat.mod_lt t c.length)
    rw [c.active t h.rank, row, ite_eq_left h.rank]
    exact mul_lt_mul_of_pos_left h.rise (pow_pos (lt_trans zero_lt_one c.dilation) _)
  fixed t i h := by
    by_cases hi : i < n
    · rw [c.active t hi, row, ite_eq_left hi, (c.legs _ (Nat.mod_lt t c.length)).fixed _ h]
    simp [row, hi]
  tie := c.tie_row

theorem period : c.path.Period w L :=
  ⟨c.length, c.dilation, fun t => congrArg j (Nat.add_mod_right t w), fun t i _ => c.shift t i⟩

theorem M_eq (ht : t < w) (hm : m ≤ n) : c.path.M t m = lowSum m (X t) := by
  unfold Row.Path.M Row.Path.U lowSum
  apply sum_congr rfl
  intro i hi
  rw [Nat.zero_add]
  exact c.small ht ((mem_range.mp hi).trans_le hm)

theorem U_eq (ht : t < w) (hm : m+k ≤ n) : c.path.U t m k = highSum m k (X t) := by
  unfold Row.Path.U highSum
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact c.small ht (by omega)

theorem band (hd : m+k ≤ n) (hb : ∀ t, t < w → InBand m k a g (X t)) :
    c.path.Band m k a g := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < w
    · rw [c.M_eq ht (by omega : m ≤ n), c.U_eq ht hd]
      exact hb _ ht
    have hw := c.length
    obtain ⟨u, rfl⟩ : ∃ u, t = u+w := ⟨t-w, by omega⟩
    obtain ⟨lo, hi⟩ := ih u (by omega)
    rw [c.period.M_scale _ (show m ≤ n by omega), c.period.U_scale _ hd,
      mul_left_comm a L, mul_left_comm (a*g) L]
    have hp := (lt_trans zero_lt_one c.dilation).le
    exact ⟨mul_le_mul_of_nonneg_left lo hp, mul_le_mul_of_nonneg_left hi hp⟩

end Circuit

end
end Transition.Window
