import TrInterlaceData

/-!
# Legal finite motions

The auxiliary real number at a join is an upper bound on the initial value
of the next moving rank and a lower bound on the endpoint of the preceding
one. Ordered rows then force a tie at every upward switch. A zero increment
can be omitted by decreasing this auxiliary number without a motion.
-/

namespace Transition.Window

variable {n : ℕ} {I : ℕ → Prop} {x y z : ℕ → ℝ} {a b c : ℝ} {i j : ℕ}

/-- A single strictly increasing coordinate. The duration of this leg is
y i − x i, and the inactive entries remain fixed. -/
structure Leg (n : ℕ) (x y : ℕ → ℝ) (i : ℕ) : Prop where
  start : Sorted n x
  stop : Sorted n y
  rank : i < n
  rise : x i < y i
  fixed : ∀ j, j ≠ i → y j = x j

theorem Leg.mono (L : Leg n x y i) (j : ℕ) : x j ≤ y j := by
  by_cases h : j = i
  · rw [h]
    exact L.rise.le
  · exact (L.fixed j h).ge

theorem Leg.tie (L : Leg n x y i) (M : Leg n y z j)
    (switch : y j ≤ y i) (up : i < j) : y i = y j :=
  le_antisymm (L.stop i j up.le M.rank) switch

/-- Linear interpolation on a single leg preserves order. -/
theorem Leg.interpolate (L : Leg n x y i) {t : ℝ} (ht : x i ≤ t) (ht' : t ≤ y i) :
    Sorted n (Function.update x i t) := by
  intro p q hpq hq
  by_cases h : p = q
  · rw [h]
  by_cases hi : p = i
  · subst p
    have hh : q ≠ i := by omega
    rw [Function.update_self, Function.update_of_ne hh, ← L.fixed q hh]
    exact ht'.trans (L.stop _ _ hpq hq)
  by_cases hj : q = i
  · subst q
    rw [Function.update_self, Function.update_of_ne hi]
    exact (L.start _ _ hpq hq).trans ht
  rw [Function.update_of_ne hi, Function.update_of_ne hj]
  exact L.start _ _ hpq hq

/-- A finite sequence with all moving ranks in I. The endpoint thresholds
pass the switch condition across arbitrary concatenations. -/
inductive Walk (n : ℕ) (I : ℕ → Prop) (x : ℕ → ℝ) (a : ℝ) :
    (ℕ → ℝ) → ℝ → Prop where
  | nil {b : ℝ} (ord : Sorted n x) (le : b ≤ a) : Walk n I x a x b
  | snoc {z y : ℕ → ℝ} {i : ℕ} {b : ℝ} (prev : Walk n I x a z (z i))
      (allow : I i) (leg : Leg n z y i) (le : b ≤ y i) : Walk n I x a y b

namespace Walk

theorem lower (p : Walk n I x a y b) (h : c ≤ b) : Walk n I x a y c := by
  cases p with
  | nil ord le => exact .nil ord (h.trans le)
  | snoc w hi step le => exact .snoc w hi step (h.trans le)

theorem append (p : Walk n I x a y b) (q : Walk n I y b z c) :
    Walk n I x a z c := by
  induction q with
  | nil _ le => exact p.lower le
  | snoc _ hi step le ih => exact .snoc ih hi step le

theorem widen (p : Walk n I x a y b) {J : ℕ → Prop} (h : ∀ i, I i → J i) :
    Walk n J x a y b := by
  induction p with
  | nil ord le => exact .nil ord le
  | snoc _ hi step le ih => exact .snoc ih (h _ hi) step le

theorem mono (p : Walk n I x a y b) (j : ℕ) : x j ≤ y j := by
  induction p with
  | nil => exact le_rfl
  | snoc _ _ step _ ih => exact ih.trans (step.mono j)

theorem fixed (p : Walk n I x a y b) (hj : ¬ I j) : y j = x j := by
  induction p with
  | nil => rfl
  | snoc _ hi step _ ih =>
    rw [step.fixed j (by rintro rfl; exact hj hi), ih]

/-- At a null motion the rows agree, and no new leg is inserted. -/
theorem one (ord : Sorted n x) (ord' : Sorted n y) (hi : i < n) (allow : I i)
    (same : ∀ j, j ≠ i → y j = x j) (inc : x i ≤ y i)
    (start : x i ≤ a) (stop : b ≤ y i) : Walk n I x a y b := by
  rcases inc.eq_or_lt with he | h
  · have eq : y = x := by
      funext j
      by_cases hj : j = i
      · rw [hj, he]
      · exact same j hj
    rw [eq]
    exact .nil ord (stop.trans (he.ge.trans start))
  · exact .snoc (.nil ord start) allow ⟨ord, ord', hi, h, same⟩ stop


private theorem realize_aux (p : Walk n I x a y b) :
    ∃ (N : ℕ) (X : ℕ → ℕ → ℝ) (j : ℕ → ℕ), X 0 = x ∧ X N = y ∧
      (∀ t, t < N → I (j t) ∧ Leg n (X t) (X (t+1)) (j t)) ∧
      (∀ t, t+1 < N → X (t+1) (j (t+1)) ≤ X (t+1) (j t)) ∧
      (0 < N → X 0 (j 0) ≤ a) ∧ (0 < N → b ≤ X N (j (N-1))) ∧ (N = 0 → b ≤ a) := by
  induction p with
  | nil _ le => exact ⟨0, fun _ => x, fun _ => 0, rfl, rfl, by simp, by simp,
      by simp, by simp, fun _ => le⟩
  | @snoc z y i b _ hi leg le ih =>
    obtain ⟨N, X, j, hx, hz, legs, switches, first, last, empty⟩ := ih
    let Y := fun t => if t = N+1 then y else X t
    let J := fun t => if t = N then i else j t
    have Yn : ∀ t, t ≤ N → Y t = X t := by
      intro t ht
      exact ite_eq_right (by omega)
    have Jn : ∀ t, t < N → J t = j t := by
      intro t ht
      exact ite_eq_right (by omega)
    have Ye : Y (N+1) = y := ite_eq_left rfl
    have Je : J N = i := ite_eq_left rfl
    refine ⟨N+1, Y, J, (Yn 0 (by omega)).trans hx, Ye, ?_, ?_, ?_, ?_, by omega⟩
    · intro t ht
      by_cases h : t = N
      · rw [h, Je, Ye, Yn _ le_rfl, hz]
        exact ⟨hi, leg⟩
      · rw [Jn t (by omega), Yn _ (by omega), Yn _ (by omega)]
        exact legs t (by omega)
    · intro t ht
      rw [Yn _ (by omega), Jn t (by omega)]
      by_cases h : t+1 = N
      · rw [h, Je, hz]
        have hl := last (by omega)
        rw [hz, show N-1 = t by omega] at hl
        exact hl
      · rw [Jn (t+1) (by omega)]
        exact switches t (by omega)
    · intro _
      rw [Yn _ (by omega)]
      by_cases h : N = 0
      · rw [← h, Je, hz]
        exact empty h
      · rw [Jn _ (by omega)]
        exact first (by omega)
    · intro _
      rw [Ye, Nat.add_sub_cancel, Je]
      exact le

theorem realize (p : Walk n I x a y b) :
    ∃ (N : ℕ) (X : ℕ → ℕ → ℝ) (j : ℕ → ℕ), X 0 = x ∧ X N = y ∧
      (∀ t, t < N → I (j t) ∧ Leg n (X t) (X (t+1)) (j t)) ∧
      (∀ t, t+1 < N → X (t+1) (j (t+1)) ≤ X (t+1) (j t)) ∧
      (0 < N → X 0 (j 0) ≤ a) ∧ (0 < N → b ≤ X N (j (N-1))) := by
  obtain ⟨N, X, j, hx, hy, legs, sw, first, last, _⟩ := p.realize_aux
  exact ⟨N, X, j, hx, hy, legs, sw, first, last⟩

end Walk

noncomputable def frame (m k : ℕ) (b t : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < m+k then join m b t i else 0

theorem frame_bottom {m k : ℕ} (b t : ℕ → ℝ) (hi : i < m) :
    frame m k b t i = b i := by
  rw [frame, ite_eq_left (by omega), join, ite_eq_left hi]

theorem frame_top {m k : ℕ} (b t : ℕ → ℝ) (hi : m ≤ i) (hi' : i < m+k) :
    frame m k b t i = t (i-m) := by
  rw [frame, ite_eq_left hi', join, ite_eq_right (by omega)]

end Transition.Window
