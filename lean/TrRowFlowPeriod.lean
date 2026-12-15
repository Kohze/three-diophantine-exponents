import TrRowFlow

/-!
# Scaling, sampling, and monotonicity on each affine piece
-/

namespace Transition.Row

open Finset

noncomputable section

variable {n w t s i m k : ℕ} {a g L x y : ℝ} {q : Path n}

namespace Flow

variable (f : Flow n)

structure Period (w : ℕ) (L : ℝ) : Prop where
  length : 0 < w
  dilation : 1 < L
  time : ∀ t, f.time (t+w) = L*f.time t
  move : ∀ t, f.j (t+w) = f.j t
  scale : ∀ x, f.time 0 ≤ x → ∀ i, i < n → f.P (L*x) i = L*f.P x i

def nodes : Path n where
  X t := f.P (f.time t)
  j := f.j
  rank := f.rank
  pos t := f.pos _ (f.increasing.monotone (Nat.zero_le t))
  ordered t := f.ordered _ (f.increasing.monotone (Nat.zero_le t))
  active t := by
    have ht := f.increasing (Nat.lt_succ_self t)
    rw [f.affine _ _ ht.le le_rfl, ite_eq_left rfl]
    exact lt_add_of_pos_right _ (sub_pos.mpr ht)
  fixed t i hi := by
    rw [f.affine _ _ (f.increasing (Nat.lt_succ_self t)).le le_rfl, ite_eq_right hi, add_zero]
  tie := f.tie

theorem finite_breaks (B : ℝ) : ∃ t, ∀ s, f.time s ≤ B → s < t := by
  obtain ⟨t, ht⟩ := f.unbounded B
  exact ⟨t, fun s hs => lt_of_not_ge fun h =>
    (not_lt_of_ge ((f.increasing.monotone h).trans hs)) ht⟩

theorem clock_nodes (t : ℕ) : f.nodes.clock t = f.time t :=
  f.clock _ (f.increasing.monotone (Nat.zero_le t))

theorem cover (h : f.time 0 ≤ x) : ∃ t, f.time t ≤ x ∧ x < f.time (t+1) := by
  obtain ⟨t, ht⟩ := f.unbounded x
  have h' : ∃ u, x < f.time (u+1) := ⟨t, ht.trans (f.increasing (Nat.lt_succ_self t))⟩
  refine ⟨Nat.find h', ?_, Nat.find_spec h'⟩
  by_cases hz : Nat.find h' = 0
  · rwa [hz]
  have hh := Nat.find_min h' (show Nat.find h'-1 < Nat.find h' by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  exact le_of_not_gt hh

theorem recover (h : f.time 0 ≤ x) (i : ℕ) : f.nodes.value x i = f.P x i := by
  obtain ⟨t, ht, ht'⟩ := f.cover h
  rw [f.nodes.interpolate (t := t) (by rwa [f.clock_nodes]) (by rw [f.clock_nodes]; exact ht'.le),
    Path.leg, f.clock_nodes, f.affine t x ht ht'.le]
  rfl

theorem bounded_leg (h : f.time t ≤ x) (h' : x ≤ f.time (t+1)) (i : ℕ) :
    f.P (f.time t) i ≤ f.P x i ∧ f.P x i ≤ f.P (f.time (t+1)) i := by
  rw [f.affine t x h h' i, f.affine t _ (h.trans h') le_rfl i]
  split <;> constructor <;> linarith

def M (m : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range m, f.P x i
def T (m k : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range k, f.P x (m+i)
def ratio (m k : ℕ) (x : ℝ) : ℝ := f.T m k x / f.M m x

theorem node_M (m t : ℕ) : f.M m (f.time t) = f.nodes.M t m := by
  simp [M, Path.M, Path.U, nodes]

theorem node_T (m k t : ℕ) : f.T m k (f.time t) = f.nodes.U t m k := rfl

theorem node_ratio (m k t : ℕ) :
    f.ratio m k (f.time t) = f.nodes.U t m k / f.nodes.M t m := by
  rw [ratio, f.node_M, f.node_T]

theorem M_pos (hm : 0 < m) (hd : m ≤ n) (hx : f.time 0 ≤ x) : 0 < f.M m x := by
  have hh := (f.pos _ hx 0 (hm.trans_le hd))
  exact hh.trans_le (single_le_sum (f := f.P x)
    (fun i hi => (f.pos _ hx _ ((mem_range.mp hi).trans_le hd)).le) (mem_range.mpr hm))

theorem T_nonneg (hd : m+k ≤ n) (hx : f.time 0 ≤ x) : 0 ≤ f.T m k x := by
  unfold T
  apply sum_nonneg
  intro i hi
  have := mem_range.mp hi
  exact (f.pos _ hx _ (by omega)).le

theorem leg_ratio (hm : 0 < m) (hd : m+k ≤ n) (h : f.time t ≤ x)
    (h' : x ≤ f.time (t+1)) :
    (f.ratio m k (f.time t) ≤ f.ratio m k x ∧
      f.ratio m k x ≤ f.ratio m k (f.time (t+1))) ∨
    (f.ratio m k (f.time (t+1)) ≤ f.ratio m k x ∧
      f.ratio m k x ≤ f.ratio m k (f.time t)) := by
  have h₀ := f.increasing.monotone (Nat.zero_le t)
  have ht := f.M_pos hm (by omega) h₀
  have hx := f.M_pos hm (by omega) (h₀.trans h)
  have hT := f.T_nonneg hd h₀
  by_cases hj : f.j t < m
  · right
    have same : ∀ y, f.time t ≤ y → y ≤ f.time (t+1) → f.T m k y = f.T m k (f.time t) := by
      intro y hy hy'
      unfold T
      apply sum_congr rfl
      intro i _
      rw [f.affine _ _ hy hy', ite_eq_right (by omega), add_zero]
    unfold ratio
    rw [same _ h h', same _ (h.trans h') le_rfl]
    constructor
    · apply div_le_div_of_nonneg_left hT hx
      exact sum_le_sum fun i _ => (f.bounded_leg h h' i).2
    · apply div_le_div_of_nonneg_left hT ht
      exact sum_le_sum fun i _ => (f.bounded_leg h h' i).1
  · left
    have same : ∀ y, f.time t ≤ y → y ≤ f.time (t+1) → f.M m y = f.M m (f.time t) := by
      intro y hy hy'
      unfold M
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [f.affine _ _ hy hy', ite_eq_right (by omega), add_zero]
    unfold ratio
    rw [same _ h h', same _ (h.trans h') le_rfl]
    constructor
    · apply div_le_div_of_nonneg_right _ ht.le
      exact sum_le_sum fun i _ => (f.bounded_leg h h' (m+i)).1
    · apply div_le_div_of_nonneg_right _ ht.le
      exact sum_le_sum fun i _ => (f.bounded_leg h h' (m+i)).2

variable {f}

theorem Period.sample (p : f.Period w L) : f.nodes.Period w L := by
  refine ⟨p.length, p.dilation, p.move, ?_⟩
  intro t i hi
  change f.P (f.time (t+w)) i = L*f.P (f.time t) i
  rw [p.time, p.scale _ (f.increasing.monotone (Nat.zero_le _)) i hi]

/-- Every coordinate tends to infinity along the half-line. -/
theorem Period.proper (p : f.Period w L) (hi : i < n) (B : ℝ) :
    ∃ z, f.time 0 ≤ z ∧ ∀ x, z ≤ x → B < f.P x i := by
  obtain ⟨t, ht⟩ := p.sample.coordinate_high hi B
  have h₀ := f.increasing.monotone (Nat.zero_le t)
  refine ⟨f.time t, h₀, ?_⟩
  intro x hx
  have h := p.sample.value_mono (x := f.time t) (by rwa [f.clock_nodes]) hx i
  rw [f.recover h₀, f.recover (h₀.trans hx)] at h
  exact ht.trans_le h

end Flow

namespace Path.Period

variable (per : q.Period w L)
include per

theorem clock_scale (t : ℕ) : q.clock (t+w) = L*q.clock t := by
  rw [q.clock_mass, q.clock_mass, per.M_scale _ le_rfl]

theorem continuous_period : per.flow.Period w L := by
  refine ⟨per.length, per.dilation, per.clock_scale, per.move, ?_⟩
  intro x hx i hi
  obtain ⟨t, ht, ht'⟩ := per.cover hx
  have hL := (lt_trans zero_lt_one per.dilation).le
  have h₁ : q.clock (t+w) ≤ L*x := by
    rw [per.clock_scale]
    exact mul_le_mul_of_nonneg_left ht hL
  have h₂ : L*x ≤ q.clock (t+w+1) := by
    rw [show t+w+1 = t+1+w by omega, per.clock_scale]
    exact mul_le_mul_of_nonneg_left ht'.le hL
  change q.value (L*x) i = L*q.value x i
  rw [q.interpolate h₁ h₂, q.interpolate ht ht'.le, leg, leg, per.clock_scale, per.move,
    per.scale _ _ hi]
  split <;> ring

end Path.Period
end
end Transition.Row
