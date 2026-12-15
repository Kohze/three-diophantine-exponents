import TrRow

/-!
# A block of legal moves

The parameter `ℓ` is the index of the largest bottom coordinate, so the
bottom has size `ℓ+1`. Its first `ℓ` entries have sum `M t ℓ` at row `t`.
In particular, index `h=0` here means a block with `h=1` in the manuscript.
-/

namespace Transition.Row.Path

noncomputable section

variable {n : ℕ} (q : Path n)

structure Period (N : ℕ) (L : ℝ) : Prop where
  length : 0 < N
  dilation : 1 < L
  move : ∀ t, q.j (t+N) = q.j t
  scale : ∀ t i, i < n → q.X (t+N) i = L * q.X t i

/-- The top run starting after move `s` is the last one reaching rank
`m+d` before the bottom move `t`. Its last top move is `e-1`. -/
structure Link (m d s e t : ℕ) : Prop where
  start : q.Start m s
  top : ∀ v, s < v → v < e → m ≤ q.j v
  hit : ∃ u, s < u ∧ u < e ∧ m+d ≤ q.j u
  stop : q.j e < m
  bound : e ≤ t
  gap : ∀ v, e ≤ v → v ≤ t → q.j v < m+d

/-- In the local estimates `t` need only be a start after the initial
selected run, up to and including the next selected start. -/
structure Block (ℓ s e t h : ℕ) : Prop extends q.Link (ℓ+1) 1 s e t where
  next : q.Start (ℓ+1) t
  minimum : ∀ v, s < v → v ≤ t → h ≤ q.j v
  attained : ∃ v, s < v ∧ v ≤ t ∧ q.j v = h

def Band (m k : ℕ) (a g : ℝ) : Prop :=
  ∀ t, a * q.M t m ≤ q.U t m k ∧ q.U t m k ≤ a * g * q.M t m

def p (ℓ s : ℕ) := q.M (s+1) ℓ / q.M (s+1) (ℓ+1)
def u (ℓ s : ℕ) := q.U (s+1) (ℓ+1) 2 / q.M (s+1) (ℓ+1)
def E (ℓ s t h : ℕ) := q.M (t+1) ℓ - (q.M (s+1) (ℓ+1) - q.X (s+1) h)
def y (ℓ s t h : ℕ) := (q.X (s+1) h - q.E ℓ s t h) / q.M (s+1) (ℓ+1)

variable {q} {s e t m d ℓ h k i : ℕ} {a g : ℝ}

theorem Link.lt (b : q.Link m d s e t) : s < e := by
  obtain ⟨_, hs, he, _⟩ := b.hit
  exact hs.trans he

theorem Link.bottom (b : q.Link m d s e t) : q.M e m = q.M (s+1) m :=
  q.M_frozen b.lt fun v hv hve => b.top v hv hve

theorem Link.step (b : q.Link m d s e t) (hdk : d ≤ k) :
    q.U (s+1) m (d+1) - q.X (s+1) m + (q.U (t+1) m k - q.U e m k)
      ≤ q.U (t+1) m d :=
  q.chain_step b.start b.hit b.bound b.gap hdk

theorem Link.peak (b : q.Link m d s e t) (hb : q.Band m k a g) :
    q.U e m k ≤ a*g*q.M (s+1) m := by
  rw [← b.bottom]
  exact (hb e).2

theorem Start.dim (hs : q.Start (ℓ+1) s) : ℓ+1 < n :=
  lt_of_le_of_lt hs.2 (q.rank (s+1))

theorem Start.total_pos (hs : q.Start (ℓ+1) s) : 0 < q.M (s+1) (ℓ+1) :=
  q.M_pos _ (Nat.lt_of_succ_lt hs.dim)

theorem Start.p_mul (hs : q.Start (ℓ+1) s) :
    q.p ℓ s * q.M (s+1) (ℓ+1) = q.M (s+1) ℓ :=
  div_mul_cancel₀ _ hs.total_pos.ne'

theorem Start.u_mul (hs : q.Start (ℓ+1) s) :
    q.u ℓ s * q.M (s+1) (ℓ+1) = q.U (s+1) (ℓ+1) 2 :=
  div_mul_cancel₀ _ hs.total_pos.ne'

theorem Start.y_mul (hs : q.Start (ℓ+1) s) (t h : ℕ) :
    q.y ℓ s t h * q.M (s+1) (ℓ+1) = q.X (s+1) h - q.E ℓ s t h :=
  div_mul_cancel₀ _ hs.total_pos.ne'

theorem Start.shift_total (hs : q.Start (ℓ+1) s) (t h : ℕ) :
    q.M (t+1) ℓ = (1 - q.y ℓ s t h) * q.M (s+1) (ℓ+1) := by
  rw [sub_mul, one_mul, hs.y_mul]
  unfold E
  ring

theorem M_index {q : Path n} (t : ℕ) (hi : i < m) (hm : m ≤ n) :
    q.X t i ≤ q.M t m := by
  induction m, hi using Nat.le_induction with
  | base =>
    rw [q.M_succ]
    exact le_add_of_nonneg_left (q.M_nonneg _ (by omega))
  | succ m _ ih =>
    rw [q.M_succ]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (q.pos _ _ hm).le)

/-- A change of residual forces the old bottom maximum into the new
residual. This also applies to the whole interval spanned by a chain. -/
theorem Start.cross_residual (ht : q.Start (ℓ+1) t) (hst : s ≤ t)
    (hchange : q.M (s+1) ℓ ≠ q.M (t+1) ℓ) :
    q.M (s+1) (ℓ+1) ≤ q.M (s+1) ℓ + q.M (t+1) ℓ := by
  have hmove : ∃ v, s < v ∧ v ≤ t ∧ q.j v < ℓ := by
    by_contra! h
    apply hchange
    exact (q.M_frozen (Nat.succ_le_succ hst) fun v hv hvt =>
      h v hv (Nat.le_of_lt_succ hvt)).symm
  obtain ⟨v, hsv, hvt, hv⟩ := hmove
  obtain ⟨i, rfl⟩ : ∃ i, ℓ = i+1 := ⟨ℓ-1, by omega⟩
  rw [q.M_succ]
  apply add_le_add_right
  have hm := ht.2
  calc
    _ ≤ q.X (v+1) (i+1) := q.mono (by omega) _
    _ ≤ q.X (t+1) i := q.cross (s := v) (u := t+1) (by omega) le_rfl (by omega) (by omega)
    _ ≤ _ := M_index _ (by omega) (Nat.le_of_succ_le ht.dim.le)

namespace Block

variable (b : q.Block ℓ s e t h)
include b

theorem start_lt : s < t := b.lt.trans_le b.bound

theorem min_le : h ≤ ℓ :=
  (b.minimum t b.start_lt le_rfl).trans (Nat.le_of_lt_succ b.next.1)

theorem fixed_prefix (hi : i ≤ h) : q.M (t+1) i = q.M (s+1) i :=
  q.M_frozen (Nat.succ_le_succ b.start_lt.le) fun v hv hvt =>
    hi.trans (b.minimum v hv (Nat.le_of_lt_succ hvt))

theorem fixed_index (hi : i < h) : q.X (t+1) i = q.X (s+1) i :=
  q.frozen (Nat.succ_le_succ b.start_lt.le) fun v hv hvt =>
    ne_of_lt (hi.trans_le (b.minimum v hv (Nat.le_of_lt_succ hvt)))

/-- Movement of the least rank must be followed by a return to the top. -/
theorem shift_index (hi : h ≤ i) (hi' : i ≤ ℓ) :
    q.X (s+1) (i+1) ≤ q.X (t+1) i := by
  obtain ⟨v, hsv, hvt, hv⟩ := b.attained
  have ht := b.next.2
  exact (q.mono (Nat.succ_le_succ hsv.le) _).trans
    (q.cross (s := v) (u := t+1) (by omega) le_rfl (by omega) (by omega))

/-- The excess in any prefix, including the empty shifted prefix,
is at most that of the entire residual. -/
theorem excess_mono {l : ℕ} (hi : h ≤ i) (hil : i ≤ l) (hl : l ≤ ℓ) :
    q.M (t+1) i - q.M (s+1) (i+1) ≤ q.M (t+1) l - q.M (s+1) (l+1) := by
  induction l, hil using Nat.le_induction with
  | base => exact le_rfl
  | succ l hil ih =>
    refine (ih (by omega)).trans ?_
    rw [q.M_succ (t+1) l, q.M_succ (s+1) (l+1)]
    linarith only [b.shift_index (hi.trans hil) (by omega)]

theorem excess_nonneg : 0 ≤ q.E ℓ s t h := by
  have h₀ := b.excess_mono (i := h) le_rfl b.min_le le_rfl
  rw [b.fixed_prefix le_rfl, q.M_succ (s+1) h] at h₀
  unfold E
  linarith only [h₀]

/-- In the paper's indexing this is (5), including equality at the last prefix. -/
theorem shift (hi : h ≤ i) (hi' : i ≤ ℓ) :
    q.M (t+1) i ≤ q.M (s+1) (i+1) - q.y ℓ s t h * q.M (s+1) (ℓ+1) := by
  rw [b.start.y_mul]
  unfold E
  linarith only [b.excess_mono hi hi' le_rfl]

theorem y_le (hh : h < ℓ) : q.y ℓ s t h ≤ q.p ℓ s := by
  apply le_of_mul_le_mul_right _ b.start.total_pos
  rw [b.start.y_mul, b.start.p_mul]
  exact (sub_le_self _ b.excess_nonneg).trans
    (M_index _ hh (Nat.le_of_succ_le b.start.dim.le))

theorem y_half (hh : h+1 < ℓ) : 2*q.y ℓ s t h ≤ q.p ℓ s := by
  have hn := b.start.dim
  have h₂ : 2*q.X (s+1) h ≤ q.M (s+1) ℓ := by
    obtain ⟨l, rfl⟩ : ∃ l, ℓ = l+1 := ⟨ℓ-1, by omega⟩
    rw [q.M_succ]
    linarith only [M_index (q := q) (s+1) (show h < l by omega) (by omega),
      q.ordered (s+1) h l (by omega) (by omega)]
  apply le_of_mul_le_mul_right _ b.start.total_pos
  rw [mul_assoc, b.start.y_mul, b.start.p_mul]
  linarith only [h₂, b.excess_nonneg]

/-- After the initial selected run, only the smallest top rank can move. -/
theorem top_growth (hk : 1 ≤ k) :
    q.U (t+1) (ℓ+1) k - q.U e (ℓ+1) k =
      q.X (t+1) (ℓ+1) - q.X e (ℓ+1) := by
  have z := q.growth (Nat.le_succ_of_le b.bound)
    (fun v hv hvt => b.gap v hv (Nat.le_of_lt_succ hvt)) hk
  simpa only [U_one] using z

theorem second_le :
    q.U (s+1) (ℓ+1) 2 - q.X (s+1) (ℓ+1) ≤ q.X e (ℓ+1) := by
  simpa only [U_one] using q.crossing_sum b.start b.hit

/-- The first inequality of (4), before dropping the nonnegative growth term. -/
theorem cash (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    q.X e (ℓ+1) + (1 - 1/a) * (q.X (t+1) (ℓ+1) - q.X e (ℓ+1))
      ≤ (g - 1 + q.y ℓ s t h) * q.M (s+1) (ℓ+1) := by
  have ht := (hb (t+1)).1
  rw [b.next.residual, b.start.shift_total t h] at ht
  have ha' : 0 < a := by linarith
  apply le_of_mul_le_mul_left _ ha'
  rw [mul_add, ← mul_assoc, mul_sub a 1, mul_one, mul_one_div, div_self ha'.ne']
  linarith only [ht, b.peak hb, b.top_growth hk]

theorem cash_simple (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    q.X e (ℓ+1) ≤ (g - 1 + q.y ℓ s t h) * q.M (s+1) (ℓ+1) := by
  have h₁ : 0 ≤ 1 - 1/a :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < a)).mpr (by linarith))
  have h₂ := q.mono (Nat.le_succ_of_le b.bound) (ℓ+1)
  exact (le_add_of_nonneg_right (mul_nonneg h₁ (sub_nonneg.mpr h₂))).trans
    (b.cash hk ha hb)

theorem lower (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    2-g ≤ q.p ℓ s + q.y ℓ s t h := by
  apply le_of_mul_le_mul_right _ b.start.total_pos
  rw [add_mul, b.start.p_mul]
  linarith only [q.mono (show s+1 ≤ e from b.lt) (ℓ+1), b.start.residual,
    b.cash_simple hk ha hb]

theorem upper (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    q.u ℓ s ≤ g - q.p ℓ s + q.y ℓ s t h := by
  apply le_of_mul_le_mul_right _ b.start.total_pos
  rw [b.start.u_mul, add_mul, sub_mul, b.start.p_mul]
  linarith only [b.second_le, b.start.residual, b.cash_simple hk ha hb]

theorem u_bound (hh : h < ℓ) (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    q.U (s+1) (ℓ+1) 2 ≤ g * q.M (s+1) (ℓ+1) := by
  have h₁ : q.u ℓ s ≤ g := by linarith only [b.upper hk ha hb, b.y_le hh]
  exact (div_le_iff₀ b.start.total_pos).mp h₁

theorem deep_bound (hh : h+1 < ℓ) (hk : 1 ≤ k) (ha : 1 < a) (hb : q.Band (ℓ+1) k a g) :
    2*q.U (s+1) (ℓ+1) 2 ≤ 2*g*q.M (s+1) (ℓ+1) - q.M (s+1) ℓ := by
  have h₁ : 2*q.u ℓ s ≤ 2*g - q.p ℓ s :=
    by linarith only [b.upper hk ha hb, b.y_half hh]
  have h₂ := mul_le_mul_of_nonneg_right h₁ b.start.total_pos.le
  rw [mul_assoc, sub_mul, b.start.p_mul, b.start.u_mul] at h₂
  exact h₂

theorem strict_bound (hh : h+1 < ℓ) (hk : 1 ≤ k) (ha : 1 < a)
    (hb : q.Band (ℓ+1) k a g) :
    q.U (s+1) (ℓ+1) 2 < g*q.M (s+1) (ℓ+1) := by
  have hn := b.start.dim
  have hp := (q.pos (s+1) h (by omega)).trans_le
    (M_index _ (show h < ℓ by omega) (by omega))
  linarith only [b.deep_bound hh hk ha hb, hp]

end Block

end
end Transition.Row.Path
