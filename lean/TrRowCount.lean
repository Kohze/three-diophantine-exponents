import TrRowPeriod

/-!
# A cyclic count of all top runs

At the entrance to a bottom move use the top mass as a potential. At the
entrance to a top move use the peak bound `agM`. A single move can increase
this potential only at a bottom-to-top switch and then by a factor at most
`g`. Counting switches in the interval of one period includes its seam.
-/

namespace Transition.Row.Path

open Finset

noncomputable section

variable {n m k s t N : ℕ} {a g L : ℝ} (q : Path n)

def startsHere (m t : ℕ) : ℕ := if q.j t < m ∧ m ≤ q.j (t+1) then 1 else 0

def excursions (m s N : ℕ) : ℕ := ∑ i ∈ range N, q.startsHere m (s+i)

theorem excursions_card (m s N : ℕ) :
    q.excursions m s N =
      ((range N).filter (fun i => q.j (s+i) < m ∧ m ≤ q.j (s+i+1))).card := by
  unfold excursions startsHere
  rw [← sum_filter]
  simp

def potential (m k : ℕ) (a g : ℝ) (t : ℕ) : ℝ :=
  if q.j t < m then q.U t m k else a*g*q.M t m

theorem bottom_move (h : q.j t < m) (k : ℕ) :
    q.U (t+1) m k = q.U t m k := by
  unfold U
  apply sum_congr rfl
  exact fun _ _ => q.fixed _ _ (by omega)

theorem top_move (h : m ≤ q.j t) :
    q.M (t+1) m = q.M t m := by
  apply q.M_frozen (Nat.le_succ t)
  intro v hv hvt
  rwa [show v = t by omega]

variable {q}

theorem Band.growth (hb : q.Band m k a g) (hm : 0 < m) (hd : m ≤ n) (ha : 0 < a) :
    1 ≤ g := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
  apply le_of_mul_le_mul_left _ (mul_pos ha (q.M_pos 0 hd))
  rw [mul_one, mul_right_comm]
  exact (hb 0).1.trans (hb 0).2

theorem Band.positive (hb : q.Band m k a g) (hm : 0 < m) (hd : m ≤ n)
    (ha : 0 < a) (t : ℕ) : 0 < q.potential m k a g t := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
  have pos := (mul_pos ha (q.M_pos t hd)).trans_le (hb t).1
  unfold potential
  split
  · exact pos
  exact pos.trans_le (hb t).2

theorem Band.step (hb : q.Band m k a g) (hg : 0 ≤ g) (t : ℕ) :
    q.potential m k a g (t+1) ≤ q.potential m k a g t * g ^ q.startsHere m t := by
  unfold potential startsHere
  by_cases h : q.j t < m
  · have eq := q.bottom_move h k
    by_cases h' : q.j (t+1) < m
    · simp [h, h', not_le.mpr h', eq]
    simp only [ite_eq_right h', ite_eq_left h, ite_eq_left (And.intro h (le_of_not_gt h')),
      pow_one]
    rw [mul_right_comm a, ← eq]
    exact mul_le_mul_of_nonneg_right (hb (t+1)).1 hg
  · have eq := q.top_move (le_of_not_gt h)
    by_cases h' : q.j (t+1) < m
    · simpa [h, h', eq] using (hb (t+1)).2
    simp [h, h', eq]

theorem Band.interval (hb : q.Band m k a g) (hg : 0 ≤ g) (s N : ℕ) :
    q.potential m k a g (s+N) ≤ q.potential m k a g s * g ^ q.excursions m s N := by
  induction N with
  | zero => simp [excursions]
  | succ N ih =>
    have eq : q.excursions m s (N+1) = q.excursions m s N + q.startsHere m (s+N) :=
      sum_range_succ _ _
    rw [eq, pow_add, ← mul_assoc, ← Nat.add_assoc]
    exact (hb.step hg _).trans (mul_le_mul_of_nonneg_right ih (pow_nonneg hg _))

theorem Period.potential_scale (per : q.Period N L) (hd : m+k ≤ n) (a g : ℝ) (s : ℕ) :
    q.potential m k a g (s+N) = L*q.potential m k a g s := by
  unfold potential
  rw [per.move, per.U_scale _ hd, per.M_scale _ (show m ≤ n by omega)]
  split
  · rfl
  ring

theorem Period.excursion_bound (per : q.Period N L) (hm : 0 < m)
    (hd : m+k ≤ n) (ha : 0 < a) (hb : q.Band m k a g) (s : ℕ) :
    L ≤ g ^ q.excursions m s N := by
  have hg := hb.growth hm (by omega) ha
  have z := hb.interval (by linarith) s N
  rw [per.potential_scale hd, mul_comm L] at z
  exact le_of_mul_le_mul_left z (hb.positive hm (by omega) ha s)

theorem Period.excursions_eq (per : q.Period N L) (m s : ℕ) :
    q.excursions m s N = q.excursions m 0 N := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have z := sum_range_succ' (fun i => q.startsHere m (s+i)) N
    rw [sum_range_succ] at z
    have h : q.startsHere m (s+N) = q.startsHere m s := by
      unfold startsHere
      rw [show s+N+1 = s+1+N by omega, per.move, per.move]
    rw [h, Nat.add_zero] at z
    rw [← ih]
    unfold excursions
    rw [add_right_cancel z]
    apply sum_congr rfl
    intro i _
    rw [show s+1+i = s+(i+1) by omega]

end
end Transition.Row.Path
