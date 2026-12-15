import TrBase

/-!
# Ordered piecewise linear motion

Rows are read at break points. All indices, including coordinate indices, start
at zero. The move of rank `j t` goes from `X t` to `X (t+1)`. In particular,
the start following a bottom move `s` is read at `s+1`. We only use increasing
motions, unchanged inactive entries, and ties at the ends of upward switches.
No crossing or prefix estimate is included in the definition of a path.
-/

namespace Transition.Row

open Finset

noncomputable section

structure Path (n : ℕ) where
  X : ℕ → ℕ → ℝ
  j : ℕ → ℕ
  rank : ∀ t, j t < n
  pos : ∀ t i, i < n → 0 < X t i
  ordered : ∀ t i l, i ≤ l → l < n → X t i ≤ X t l
  active : ∀ t, X t (j t) < X (t+1) (j t)
  fixed : ∀ t i, i ≠ j t → X (t+1) i = X t i
  tie : ∀ t, j t < j (t+1) → X (t+1) (j t) = X (t+1) (j (t+1))

namespace Path

variable {n : ℕ} (q : Path n)

def U (t m d : ℕ) : ℝ := ∑ i ∈ range d, q.X t (m+i)
def M (t m : ℕ) : ℝ := q.U t 0 m
def Start (m s : ℕ) : Prop := q.j s < m ∧ m ≤ q.j (s+1)

variable {s t e u m h i d k : ℕ}

theorem mono (hst : s ≤ t) (i : ℕ) : q.X s i ≤ q.X t i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    apply ih.trans
    by_cases hi : i = q.j t
    · rw [hi]
      exact (q.active t).le
    · exact (q.fixed t i hi).ge

theorem frozen (hst : s ≤ t) (hf : ∀ v, s ≤ v → v < t → i ≠ q.j v) :
    q.X t i = q.X s i := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [q.fixed t i (hf t ht (by omega))]
    exact ih fun v hv hvt => hf v hv (by omega)

/-- Every upward switch forces a tie across every intervening cut. -/
theorem tie_cut (hl : q.j s ≤ i) (hr : i < q.j (s+1)) :
    q.X (s+1) i = q.X (s+1) (i+1) := by
  have hrk := q.rank (s+1)
  apply le_antisymm (q.ordered _ _ _ (by omega) (by omega))
  calc
    _ ≤ q.X (s+1) (q.j (s+1)) := q.ordered _ _ _ hr hrk
    _ = q.X (s+1) (q.j s) := (q.tie s (by omega)).symm
    _ ≤ _ := q.ordered _ _ _ hl (by omega)

theorem Start.tie {q : Path n} (hs : q.Start (i+1) s) :
    q.X (s+1) i = q.X (s+1) (i+1) :=
  q.tie_cut (Nat.le_of_lt_succ hs.1) hs.2

/-- If the moving index passes a cut, it passes it on two adjacent moves. -/
theorem pass (hst : s ≤ t) (hl : q.j s ≤ i) (hr : i < q.j t) :
    ∃ v, s ≤ v ∧ v < t ∧ q.j v ≤ i ∧ i < q.j (v+1) := by
  induction t, hst using Nat.le_induction with
  | base => omega
  | succ t ht ih =>
    by_cases hti : q.j t ≤ i
    · exact ⟨t, ht, by omega, hti, hr⟩
    · obtain ⟨v, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      exact ⟨v, h₁, by omega, h₃, h₄⟩

/-- The first row is taken just after the lower move, the last just before
or after the higher one. This includes a jump across the cut at the start. -/
theorem cross (hsu : s ≤ u) (hut : u ≤ t)
    (hl : q.j s ≤ i) (hr : i < q.j u) :
    q.X (s+1) (i+1) ≤ q.X t i := by
  obtain ⟨v, hsv, hvu, hv, hv'⟩ := q.pass hsu hl hr
  calc
    _ ≤ q.X (v+1) (i+1) := q.mono (by omega) _
    _ = q.X (v+1) i := (q.tie_cut hv hv').symm
    _ ≤ _ := q.mono (by omega) _

@[simp] theorem U_zero (t m : ℕ) : q.U t m 0 = 0 := by simp [U]
@[simp] theorem U_one (t m : ℕ) : q.U t m 1 = q.X t m := by simp [U]

theorem U_succ (t m d : ℕ) :
    q.U t m (d+1) = q.U t m d + q.X t (m+d) :=
  sum_range_succ _ _

theorem M_succ (t m : ℕ) : q.M t (m+1) = q.M t m + q.X t m := by
  simp only [M, U_succ, Nat.zero_add]

theorem Start.residual {q : Path n} (hs : q.Start (m+1) s) :
    q.M (s+1) (m+1) = q.M (s+1) m + q.X (s+1) (m+1) := by
  rw [q.M_succ, hs.tie]

theorem U_mono (hst : s ≤ t) (m k : ℕ) : q.U s m k ≤ q.U t m k :=
  sum_le_sum fun _ _ => q.mono hst _

theorem M_mono (hst : s ≤ t) (m : ℕ) : q.M s m ≤ q.M t m :=
  q.U_mono hst 0 m

theorem M_nonneg (t : ℕ) (hm : m ≤ n) : 0 ≤ q.M t m := by
  unfold M U
  apply sum_nonneg
  intro i hi
  have := mem_range.mp hi
  exact (q.pos _ _ (by omega)).le

theorem M_pos (t : ℕ) (hm : m < n) : 0 < q.M t (m+1) := by
  rw [q.M_succ]
  exact add_pos_of_nonneg_of_pos (q.M_nonneg t hm.le) (q.pos t m hm)

/-- Sum of the cut crossings, for a run reaching the (d+1)st top rank. -/
theorem crossing_sum (hs : q.Start m s)
    (hit : ∃ u, s < u ∧ u < e ∧ m+d ≤ q.j u) :
    q.U (s+1) m (d+1) - q.X (s+1) m ≤ q.U e m d := by
  obtain ⟨u, hsu, hue, hu⟩ := hit
  unfold U
  rw [sum_range_succ']
  simp only [Nat.add_zero, add_sub_cancel_right]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  have := hs.1
  exact q.cross hsu.le hue.le (i := m+i) (by omega) (by omega)

/-- If the high ranks are inactive, all growth of the group is in its prefix. -/
theorem growth (hst : s ≤ t) (hgap : ∀ v, s ≤ v → v < t → q.j v < m+d)
    (hdk : d ≤ k) :
    q.U t m k - q.U s m k = q.U t m d - q.U s m d := by
  induction k, hdk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hf : q.X t (m+k) = q.X s (m+k) := by
      apply q.frozen hst
      intro v hv hvt
      have := hgap v hv hvt
      omega
    rw [q.U_succ, q.U_succ, hf, add_sub_add_right_eq_sub]
    exact ih

/-- A chain link may skip any number of top runs. The last-hit condition
excludes all motion at or above the target rank in the intervening gap. -/
theorem chain_step (hs : q.Start m s)
    (hit : ∃ u, s < u ∧ u < e ∧ m+d ≤ q.j u) (het : e ≤ t)
    (hgap : ∀ v, e ≤ v → v ≤ t → q.j v < m+d) (hdk : d ≤ k) :
    q.U (s+1) m (d+1) - q.X (s+1) m + (q.U (t+1) m k - q.U e m k)
      ≤ q.U (t+1) m d := by
  have hg := q.growth (Nat.le_succ_of_le het)
    (fun v hv hvt => hgap v hv (Nat.le_of_lt_succ hvt)) hdk
  linarith only [hg, q.crossing_sum hs hit]

theorem M_frozen (hst : s ≤ t) (hf : ∀ v, s ≤ v → v < t → m ≤ q.j v) :
    q.M t m = q.M s m := by
  unfold M U
  apply sum_congr rfl
  intro i hi
  refine q.frozen hst ?_
  intro v hv hvt
  have := mem_range.mp hi
  have := hf v hv hvt
  omega

end Path
end
end Transition.Row
