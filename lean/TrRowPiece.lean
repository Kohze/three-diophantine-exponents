import TrRowLoop

/-!
# Concatenating indexed positive pieces

The thresholds at either end of a piece need not be moving entries. They
bound the initial value of the first moving entry and the final value of
the last moving entry, respectively. Their cancellation at a join proves
the switch rule for the concatenated sequence.
-/

namespace Transition.Window

open Finset

noncomputable section

structure Piece (n : ℕ) (x y : ℕ → ℝ) (u v : ℝ) where
  w : ℕ
  X : ℕ → ℕ → ℝ
  j : ℕ → ℕ
  length : 0 < w
  start : X 0 = x
  stop : X w = y
  legs : ∀ t, t < w → Leg n (X t) (X (t+1)) (j t)
  switch : ∀ t, t+1 < w → X (t+1) (j (t+1)) ≤ X (t+1) (j t)
  entrance : x (j 0) ≤ u
  exit : v ≤ y (j (w-1))

namespace Piece

variable {n m k i t s : ℕ} {u v z a g L : ℝ} {x y r : ℕ → ℝ}
variable (p : Piece n x y u v) (q : Piece n y r v z)

theorem of_walk {I : ℕ → Prop} (walk : Walk n I x u y v) (hne : x ≠ y) :
    ∃ p : Piece n x y u v, ∀ t, t < p.w → I (p.j t) := by
  obtain ⟨w, X, j, hx, hy, legs, switches, first, last⟩ := walk.realize
  have hw : 0 < w := by
    by_contra! h
    have h' : w = 0 := by omega
    subst w
    exact hne (hx.symm.trans hy)
  rw [hx] at first
  rw [hy] at last
  exact ⟨⟨w, X, j, hw, hx, hy, fun t ht => (legs t ht).2, switches, first hw, last hw⟩,
    fun t ht => (legs t ht).1⟩

theorem mono (hst : s ≤ t) (ht : t ≤ p.w) (i : ℕ) : p.X s i ≤ p.X t i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (ih (by omega)).trans ((p.legs t ht).mono i)

theorem fixed (ht : t ≤ p.w) (hi : ∀ j, j < p.w → i ≠ p.j j) : p.X t i = x i := by
  induction t with
  | zero => rw [p.start]
  | succ t ih => rw [(p.legs t ht).fixed _ (hi _ ht), ih (by omega)]

private def rows (t : ℕ) := if t ≤ p.w then p.X t else q.X (t-p.w)
private def moves (t : ℕ) := if t < p.w then p.j t else q.j (t-p.w)

private theorem rows_left (ht : t ≤ p.w) : p.rows q t = p.X t := ite_eq_left ht
private theorem rows_right (ht : p.w ≤ t) : p.rows q t = q.X (t-p.w) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [p.rows_left q le_rfl, Nat.sub_self, p.stop, q.start]
  exact ite_eq_right (not_le_of_gt h)

private theorem moves_left (ht : t < p.w) : p.moves q t = p.j t := ite_eq_left ht
private theorem moves_right (ht : p.w ≤ t) : p.moves q t = q.j (t-p.w) :=
  ite_eq_right (not_lt_of_ge ht)

def glue : Piece n x r u z where
  w := p.w+q.w
  X := p.rows q
  j := p.moves q
  length := Nat.add_pos_left p.length _
  start := (p.rows_left q (Nat.zero_le _)).trans p.start
  stop := by rw [p.rows_right q (by omega), Nat.add_sub_cancel_left, q.stop]
  legs t ht := by
    rcases lt_or_ge t p.w with h|h
    · rw [p.rows_left q h.le, p.rows_left q h, p.moves_left q h]
      exact p.legs _ h
    rw [p.rows_right q h, p.rows_right q (by omega), p.moves_right q h,
      show t+1-p.w = t-p.w+1 by omega]
    exact q.legs _ (by omega)
  switch t ht := by
    rcases lt_or_ge t p.w with h|h
    · rw [p.moves_left q h, p.rows_left q h]
      rcases lt_or_eq_of_le (show t+1 ≤ p.w from h) with h'|h'
      · rw [p.moves_left q h']
        exact p.switch _ h'
      rw [h', p.moves_right q le_rfl, Nat.sub_self, show t.succ = p.w from h', p.stop]
      exact q.entrance.trans (by simpa only [show p.w-1 = t by omega] using p.exit)
    rw [p.rows_right q (by omega), p.moves_right q h, p.moves_right q (by omega),
      show t+1-p.w = t-p.w+1 by omega]
    exact q.switch _ (by omega)
  entrance := by rw [p.moves_left q p.length]; exact p.entrance
  exit := by
    have hw := q.length
    rw [p.moves_right q (by omega), show p.w+q.w-1-p.w = q.w-1 by omega]
    exact q.exit

theorem length_glue : (p.glue q).w = p.w + q.w := rfl

theorem X_left (ht : t ≤ p.w) : (p.glue q).X t = p.X t := p.rows_left q ht
theorem X_right (t : ℕ) : (p.glue q).X (p.w+t) = q.X t := by
  exact (p.rows_right q (show p.w ≤ p.w+t by omega)).trans (by rw [Nat.add_sub_cancel_left])
theorem j_left (ht : t < p.w) : (p.glue q).j t = p.j t := p.moves_left q ht
theorem j_right (t : ℕ) : (p.glue q).j (p.w+t) = q.j t := by
  exact (p.moves_right q (show p.w ≤ p.w+t by omega)).trans (by rw [Nat.add_sub_cancel_left])

def Bounded (m k : ℕ) (a g : ℝ) : Prop := ∀ t, t < p.w → InBand m k a g (p.X t)

theorem glue_bounded (hp : p.Bounded m k a g) (hq : q.Bounded m k a g) :
    (p.glue q).Bounded m k a g := by
  intro t ht
  rw [length_glue] at ht
  rcases lt_or_ge t p.w with h|h
  · rw [p.X_left q h.le]
    exact hp _ h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [p.X_right]
  exact hq _ (by omega)

/-- Count bottom-to-top switches. The argument `next` supplies the moving
index of the following piece, including the seam of a period. -/
def count (m next : ℕ) : ℕ :=
  ∑ t ∈ range p.w, if p.j t < m ∧ m ≤ (if t+1 < p.w then p.j (t+1) else next) then 1 else 0

theorem count_glue (m next : ℕ) :
    (p.glue q).count m next = p.count m (q.j 0) + q.count m next := by
  unfold count
  rw [length_glue, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have h := mem_range.mp ht
    have hw := q.length
    rw [p.j_left q h, ite_eq_left (show t+1 < p.w+q.w by omega)]
    by_cases h' : t+1 < p.w
    · rw [p.j_left q h', ite_eq_left h']
    rw [ite_eq_right h']
    have he : (p.glue q).j (t+1) = q.j 0 := by
      rw [show t+1 = p.w+0 by omega, j_right]
    rw [he]
  · apply sum_congr rfl
    intro t _
    rw [p.j_right q, Nat.add_assoc, p.j_right q]
    simp only [Nat.add_lt_add_iff_left]

theorem count_top (m next : ℕ) (h : ∀ t, t < p.w → m ≤ p.j t) :
    p.count m next = 0 := by
  apply sum_eq_zero
  intro t ht
  simp [not_lt.mpr (h _ (mem_range.mp ht))]

theorem count_bottom (hn : m ≤ i) (h : ∀ t, t < p.w → p.j t < m) :
    p.count m i = 1 := by
  have hw := p.length
  unfold count
  rw [show p.w = p.w-1+1 by omega, sum_range_succ]
  have hz : (∑ t ∈ range (p.w-1), if p.j t < m ∧ m ≤
      (if t+1 < p.w-1+1 then p.j (t+1) else i) then 1 else 0) = (0:ℕ) := by
    apply sum_eq_zero
    intro t ht
    have := mem_range.mp ht
    simp [show t+1 < p.w-1+1 by omega, not_le.mpr (h (t+1) (by omega))]
  rw [hz]
  simp [h (p.w-1) (by omega), hn]

theorem circuit (hd : 1 < L) (hx : ∀ i, i < n → 0 < x i)
    (hs : ∀ i, i < n → y i = L*x i) (he : v = L*u) : Circuit n p.w L p.X p.j := by
  refine ⟨p.length, hd, ?_, p.legs, ?_, p.switch, ?_⟩
  · intro i hi
    rw [p.start, p.stop, hs _ hi]
  · rw [p.start]
    exact hx
  · rw [p.stop, hs _ (p.legs _ p.length).rank]
    exact (mul_le_mul_of_nonneg_left p.entrance (by linarith : 0 ≤ L)).trans
      (he ▸ p.exit)

theorem excursions (c : Circuit n p.w L p.X p.j) (m : ℕ) :
    c.path.excursions m 0 p.w = p.count m (p.j 0) := by
  unfold Row.Path.excursions Row.Path.startsHere count
  apply sum_congr rfl
  intro t ht
  have h := mem_range.mp ht
  have he : c.path.j t = p.j t := congrArg p.j (Nat.mod_eq_of_lt h)
  have he' : c.path.j (t+1) = if t+1 < p.w then p.j (t+1) else p.j 0 := by
    change p.j ((t+1)%p.w) = _
    by_cases h' : t+1 < p.w
    · rw [ite_eq_left h', Nat.mod_eq_of_lt h']
    rw [ite_eq_right h', show t+1 = p.w by omega, Nat.mod_self]
  rw [Nat.zero_add, he, he']

end Piece
end
end Transition.Window
