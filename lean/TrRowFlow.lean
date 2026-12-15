import TrSpectrum

/-!
# Transfer between paths and continuous piecewise affine systems

The clock of a path is its total mass. A continuous system below is
parametrized by this clock on a closed half-line. The affine law holds on
each *closed* leg, so agreement at common endpoints is part of the proof.
The break sequence is unbounded, and no finite interval contains infinitely
many breaks. This construction uses no dimension-specific hypotheses.
-/

namespace Transition.Row

open Finset

noncomputable section

structure Flow (n : ℕ) where
  P : ℝ → ℕ → ℝ
  time : ℕ → ℝ
  j : ℕ → ℕ
  increasing : StrictMono time
  unbounded : ∀ B : ℝ, ∃ t, B < time t
  rank : ∀ t, j t < n
  pos : ∀ x, time 0 ≤ x → ∀ i, i < n → 0 < P x i
  ordered : ∀ x, time 0 ≤ x → ∀ i l, i ≤ l → l < n → P x i ≤ P x l
  clock : ∀ x, time 0 ≤ x → (∑ i ∈ range n, P x i) = x
  continuous : ∀ i, i < n → ContinuousOn (fun x => P x i) (Set.Ici (time 0))
  affine : ∀ t x, time t ≤ x → x ≤ time (t+1) → ∀ i,
    P x i = P (time t) i + if i = j t then x - time t else 0
  tie : ∀ t, j t < j (t+1) → P (time (t+1)) (j t) = P (time (t+1)) (j (t+1))

variable {n w t s i m k : ℕ} {a g L x y : ℝ} {q : Path n}

namespace Path

variable (q)

def clock (t : ℕ) : ℝ := ∑ i ∈ range n, q.X t i

theorem clock_mass (t : ℕ) : q.clock t = q.M t n := by
  simp [clock, M, U]

theorem clock_step (t : ℕ) :
    q.clock (t+1) - q.clock t = q.X (t+1) (q.j t) - q.X t (q.j t) := by
  unfold clock
  rw [← sum_sub_distrib]
  exact sum_eq_single (q.j t) (fun i _ h => sub_eq_zero.mpr (q.fixed t i h))
    (fun h => False.elim (h (mem_range.mpr (q.rank t))))

theorem clock_strict : StrictMono q.clock := by
  apply strictMono_nat_of_lt_succ
  intro t
  exact sub_pos.mp (by rw [q.clock_step]; exact sub_pos.mpr (q.active t))

theorem clock_pos (t : ℕ) : 0 < q.clock t := by
  rw [q.clock_mass]
  exact (q.pos _ _ (q.rank t)).trans_le (M_index _ (q.rank t) le_rfl)

def leg (t : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  q.X t i + if i = q.j t then x-q.clock t else 0

theorem leg_left (t i : ℕ) : q.leg t (q.clock t) i = q.X t i := by simp [leg]

theorem leg_right (t i : ℕ) : q.leg t (q.clock (t+1)) i = q.X (t+1) i := by
  unfold leg
  by_cases h : i = q.j t
  · rw [ite_eq_left h, h, q.clock_step]
    ring
  rw [ite_eq_right h, add_zero, q.fixed t i h]

theorem leg_mono (t : ℕ) (h : x ≤ y) (i : ℕ) : q.leg t x i ≤ q.leg t y i := by
  unfold leg
  split
  · exact add_le_add_right (sub_le_sub_right h _) _
  exact le_rfl

open scoped Classical in
def locate (x : ℝ) : ℕ :=
  if h : ∃ t, x < q.clock (t+1) then Nat.find h else 0

def value (x : ℝ) (i : ℕ) := q.leg (q.locate x) x i

theorem locate_unique (hx : q.clock t ≤ x) (hx' : x < q.clock (t+1)) :
    q.locate x = t := by
  classical
  have h : ∃ u, x < q.clock (u+1) := ⟨t, hx'⟩
  rw [locate, dite_eq_left h]
  apply le_antisymm (Nat.find_min' h hx')
  exact le_of_not_gt fun h' => (not_lt_of_ge ((q.clock_strict.monotone h').trans hx))
    (Nat.find_spec h)

theorem vertex (t i : ℕ) : q.value (q.clock t) i = q.X t i := by
  unfold value
  rw [q.locate_unique le_rfl (q.clock_strict (Nat.lt_succ_self _)), q.leg_left]

theorem interpolate (hx : q.clock t ≤ x) (hx' : x ≤ q.clock (t+1)) (i : ℕ) :
    q.value x i = q.leg t x i := by
  rcases hx'.eq_or_lt with h|h
  · rw [h, q.vertex, q.leg_right]
  rw [value, q.locate_unique hx h]

theorem bounds (hx : q.clock t ≤ x) (hx' : x ≤ q.clock (t+1)) (i : ℕ) :
    q.X t i ≤ q.value x i ∧ q.value x i ≤ q.X (t+1) i := by
  rw [q.interpolate hx hx', ← q.leg_left t i, ← q.leg_right t i]
  exact ⟨q.leg_mono _ hx _, q.leg_mono _ hx' _⟩

variable {q}

namespace Period

variable (per : q.Period w L)
include per

theorem coordinate_high (hi : i < n) (B : ℝ) : ∃ t, B < q.X t i := by
  have h : ∀ j, q.X (j*w) i = L^j*q.X 0 i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, per.scale _ _ hi, ih, pow_succ', mul_assoc]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B/q.X 0 i) per.dilation
  exact ⟨j*w, by rw [h]; exact (div_lt_iff₀ (q.pos _ _ hi)).mp hj⟩

theorem clock_high (B : ℝ) : ∃ t, B < q.clock t := by
  obtain ⟨t, ht⟩ := per.coordinate_high (q.rank 0) B
  exact ⟨t, by rw [q.clock_mass]; exact ht.trans_le (M_index t (q.rank 0) le_rfl)⟩

theorem cover (hx : q.clock 0 ≤ x) : ∃ t, q.clock t ≤ x ∧ x < q.clock (t+1) := by
  obtain ⟨t, ht⟩ := per.clock_high x
  have h : ∃ u, x < q.clock (u+1) := ⟨t, ht.trans (q.clock_strict (Nat.lt_succ_self t))⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  by_cases hz : Nat.find h = 0
  · rwa [hz]
  have h' := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
  rw [Nat.sub_add_cancel (by omega)] at h'
  exact le_of_not_gt h'

theorem value_mono (hx : q.clock 0 ≤ x) (hxy : x ≤ y) (i : ℕ) :
    q.value x i ≤ q.value y i := by
  obtain ⟨s, hs, hs'⟩ := per.cover hx
  obtain ⟨t, ht, ht'⟩ := per.cover (hx.trans hxy)
  rcases lt_or_ge s t with h|h
  · exact (q.bounds hs hs'.le i).2.trans
      ((q.mono h i).trans (q.bounds ht ht'.le i).1)
  have h' := (q.clock_strict.monotone h).trans hs
  rw [q.interpolate h' (hxy.trans ht'.le), q.interpolate ht ht'.le]
  exact q.leg_mono _ hxy _

theorem mass (hx : q.clock 0 ≤ x) : (∑ i ∈ range n, q.value x i) = x := by
  obtain ⟨t, ht, ht'⟩ := per.cover hx
  simp only [q.interpolate ht ht'.le, leg, sum_add_distrib, sum_ite_eq',
    ite_eq_left (mem_range.mpr (q.rank t))]
  change q.clock t + (x-q.clock t) = x
  ring

theorem nonexpanding (hx : q.clock 0 ≤ x) (hxy : x ≤ y) (hi : i < n) :
    q.value y i - q.value x i ≤ y - x := by
  have h := single_le_sum (s := range n) (f := fun i => q.value y i - q.value x i)
    (fun j _ => sub_nonneg.mpr (per.value_mono hx hxy j)) (mem_range.mpr hi)
  rw [sum_sub_distrib, per.mass hx, per.mass (hx.trans hxy)] at h
  exact h

theorem continuous (hi : i < n) :
    ContinuousOn (fun x => q.value x i) (Set.Ici (q.clock 0)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε, he, ?_⟩
  intro y hy h
  rw [Real.dist_eq] at h ⊢
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (per.value_mono hx hxy i))]
    exact (per.nonexpanding hx hxy hi).trans_lt h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (per.value_mono hy hyx i))]
  exact (per.nonexpanding hy hyx hi).trans_lt h

theorem ordered (hx : q.clock 0 ≤ x) {l : ℕ} (hil : i ≤ l) (hl : l < n) :
    q.value x i ≤ q.value x l := by
  obtain ⟨t, ht, ht'⟩ := per.cover hx
  rcases hil.eq_or_lt with h|h
  · rw [h]
  by_cases hi : i = q.j t
  · have hh : l ≠ q.j t := by omega
    exact (q.bounds ht ht'.le i).2.trans ((q.ordered _ _ _ hil hl).trans
      ((q.fixed t l hh).le.trans (q.bounds ht ht'.le l).1))
  have he : q.value x i = q.X t i := by
    rw [q.interpolate ht ht'.le, leg, ite_eq_right hi, add_zero]
  rw [he]
  exact (q.ordered _ _ _ hil hl).trans (q.bounds ht ht'.le l).1

def flow : Flow n where
  P := q.value
  time := q.clock
  j := q.j
  increasing := q.clock_strict
  unbounded := per.clock_high
  rank := q.rank
  pos _ hx i hi := by
    have h := per.value_mono (x := q.clock 0) le_rfl hx i
    rw [q.vertex] at h
    exact (q.pos _ _ hi).trans_le h
  ordered _ hx _ _ hil hl := per.ordered hx hil hl
  clock _ hx := per.mass hx
  continuous _ hi := per.continuous hi
  affine t _ hx hx' i := by rw [q.vertex]; exact q.interpolate hx hx' i
  tie t up := by rw [q.vertex, q.vertex]; exact q.tie t up

end Period
end Path

end
end Transition.Row
