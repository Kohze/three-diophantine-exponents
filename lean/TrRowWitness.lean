import TrRowPiece
import TrInterlace

/-!
# Realization of the window construction as an ordered periodic path

The strict growth of both masses forces two nonempty motions in each
excursion. We concatenate all the resulting pieces and prove the exact
count. All intermediate vertices satisfy the band, with equality at the
initial row and at the end of the first top run.
-/

namespace Transition.Window

open Finset

noncomputable section

variable {n m k s t : ℕ} {u v a g : ℝ} {x y : ℕ → ℝ}

namespace Piece

variable (p : Piece n x y u v)

theorem low_mono (hst : s ≤ t) (ht : t ≤ p.w) :
    lowSum m (p.X s) ≤ lowSum m (p.X t) :=
  sum_le_sum fun _ _ => p.mono hst ht _

theorem high_mono (hst : s ≤ t) (ht : t ≤ p.w) :
    highSum m k (p.X s) ≤ highSum m k (p.X t) :=
  sum_le_sum fun _ _ => p.mono hst ht _

theorem top_bounded (hx : InBand m k a g x) (hy : InBand m k a g y)
    (top : ∀ t, t < p.w → m ≤ p.j t) : p.Bounded m k a g := by
  have hlo : ∀ t, t ≤ p.w → lowSum m (p.X t) = lowSum m x := by
    intro t ht
    unfold lowSum
    apply sum_congr rfl
    intro i hi
    exact p.fixed ht fun j hj => ne_of_lt ((mem_range.mp hi).trans_le (top _ hj))
  intro t ht
  have h₁ := p.high_mono (m := m) (k := k) (Nat.zero_le t) ht.le
  have h₂ := p.high_mono (m := m) (k := k) ht.le le_rfl
  rw [p.start] at h₁
  rw [p.stop] at h₂
  have h₃ := hlo _ le_rfl
  rw [p.stop] at h₃
  unfold InBand
  rw [hlo t ht.le]
  exact ⟨hx.1.trans h₁, h₂.trans (by rw [← h₃]; exact hy.2)⟩

theorem bottom_bounded (ha : 0 < a) (hg : 1 < g) (hx : InBand m k a g x)
    (hy : InBand m k a g y) (bot : ∀ t, t < p.w → p.j t < m) : p.Bounded m k a g := by
  have hhi : ∀ t, t ≤ p.w → highSum m k (p.X t) = highSum m k x := by
    intro t ht
    unfold highSum
    apply sum_congr rfl
    intro i _
    exact p.fixed ht fun j hj => ne_of_gt ((bot j hj).trans_le (Nat.le_add_right _ _))
  intro t ht
  have h₁ := p.low_mono (m := m) (Nat.zero_le t) ht.le
  have h₂ := p.low_mono (m := m) ht.le le_rfl
  rw [p.start] at h₁
  rw [p.stop] at h₂
  have h₃ := hhi _ le_rfl
  rw [p.stop] at h₃
  unfold InBand
  rw [hhi t ht.le]
  exact ⟨(mul_le_mul_of_nonneg_left h₂ ha.le).trans (hy.1.trans h₃.le),
    hx.2.trans (mul_le_mul_of_nonneg_left h₁
      (mul_pos ha (lt_trans zero_lt_one hg)).le)⟩

end Piece

namespace Rows

variable {N r e i j : ℕ} {ρ : ℝ} {M : ℕ → ℝ} {B T : ℕ → ℕ → ℝ}
variable (rows : Rows N r e g a ρ M B T)

local notation "F" => frame (e+1) (r+2)
local notation "lo" => lowSum (e+1)
local notation "hi" => highSum (e+1) (r+2)

include rows

theorem frame_low (h : i ≤ N) (j : ℕ) : lo (F (B i) (T j)) = M i := by
  rw [← rows.b_sum _ h]
  unfold lowSum
  apply sum_congr rfl
  intro l hl
  exact frame_bottom _ _ (mem_range.mp hl)

theorem frame_high (i : ℕ) (h : j ≤ N) : hi (F (B i) (T j)) = a * M j := by
  rw [← rows.t_sum _ h]
  unfold highSum
  apply sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  rw [frame_top _ _ (by omega) (by omega), Nat.add_sub_cancel_left]

theorem frame_start (h : i ≤ N) : InBand (e+1) (r+2) a g (F (B i) (T i)) := by
  unfold InBand
  rw [rows.frame_low h, rows.frame_high _ h, mul_assoc]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (rows.m_pos _ h).le rows.g_one.le) rows.a_pos.le⟩

theorem frame_end (h : i < N) : InBand (e+1) (r+2) a g (F (B i) (T (i+1))) := by
  unfold InBand
  rw [rows.frame_low h.le, rows.frame_high _ h, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (rows.m_inc i h).le rows.a_pos.le,
    mul_le_mul_of_nonneg_left (rows.m_cap i h) rows.a_pos.le⟩

/-- Every excursion is nonempty in both groups. Its peak row is internal. -/
theorem excursion (h : i < N) :
    ∃ p : Piece (e+1+(r+2)) (F (B i) (T i)) (F (B (i+1)) (T (i+1))) (B i e) (B (i+1) e),
      p.Bounded (e+1) (r+2) a g ∧ e+1 ≤ p.j 0 ∧
      (∀ j, e+1 ≤ j → p.count (e+1) j = 1) ∧
      ∃ t, t < p.w ∧ p.X t = F (B i) (T (i+1)) := by
  obtain ⟨wt, wb⟩ := rows.walks _ h
  have ht : F (B i) (T i) ≠ F (B i) (T (i+1)) := by
    intro he
    have eq := congrArg (highSum (e+1) (r+2)) he
    rw [rows.frame_high _ h.le, rows.frame_high _ h] at eq
    exact (mul_lt_mul_of_pos_left (rows.m_inc i h) rows.a_pos).ne eq
  have hb : F (B i) (T (i+1)) ≠ F (B (i+1)) (T (i+1)) := by
    intro he
    have eq := congrArg (lowSum (e+1)) he
    rw [rows.frame_low h.le, rows.frame_low h] at eq
    exact (rows.m_inc i h).ne eq
  obtain ⟨p, tp⟩ := Piece.of_walk wt ht
  obtain ⟨q, bq⟩ := Piece.of_walk wb hb
  refine ⟨p.glue q, p.glue_bounded q
    (p.top_bounded (rows.frame_start h.le) (rows.frame_end h) tp)
    (q.bottom_bounded rows.a_pos rows.g_one (rows.frame_end h) (rows.frame_start h) bq),
    ?_, ?_, p.w, ?_, ?_⟩
  · rw [p.j_left q p.length]
    exact tp 0 p.length
  · intro j hj
    rw [p.count_glue, p.count_top _ _ tp, q.count_bottom hj bq, zero_add]
  · rw [p.length_glue]
    exact Nat.lt_add_of_pos_right q.length
  · rw [p.X_left q le_rfl, p.stop]

theorem concatenate (hp : 0 < i) (h : i ≤ N) :
    ∃ p : Piece (e+1+(r+2)) (F (B 0) (T 0)) (F (B i) (T i)) (B 0 e) (B i e),
      p.Bounded (e+1) (r+2) a g ∧ e+1 ≤ p.j 0 ∧
      (∀ j, e+1 ≤ j → p.count (e+1) j = i) ∧
      ∃ t, t < p.w ∧ p.X t = F (B 0) (T 1) := by
  induction i, hp using Nat.le_induction with
  | base => exact rows.excursion h
  | succ i hp ih =>
    obtain ⟨p, bounds, first, count, t, ht, he⟩ := ih (by omega)
    obtain ⟨q, bounds', first', count', _⟩ := rows.excursion h
    refine ⟨p.glue q, p.glue_bounded q bounds bounds', ?_, ?_, t, ?_, ?_⟩
    · rw [p.j_left q p.length]
      exact first
    · intro j hj
      rw [p.count_glue, count _ first', count' j hj]
    · rw [p.length_glue]
      exact ht.trans_le (Nat.le_add_right _ _)
    · rw [p.X_left q ht.le]
      exact he

theorem positive (j : ℕ) (hj : j < e+1+(r+2)) : 0 < F (B 0) (T 0) j := by
  by_cases h : j < e+1
  · rw [frame_bottom _ _ h]
    exact rows.b_pos _ (Nat.zero_le _) _ h
  rw [frame_top _ _ (by omega) hj]
  exact rows.t_pos _ (Nat.zero_le _) _ (by omega)

theorem scale (j : ℕ) (hj : j < e+1+(r+2)) :
    F (B N) (T N) j = ρ * F (B 0) (T 0) j := by
  by_cases h : j < e+1
  · rw [frame_bottom _ _ h, frame_bottom _ _ h]
    exact rows.b_scale _ h
  rw [frame_top _ _ (by omega) hj, frame_top _ _ (by omega) hj]
  exact rows.t_scale _ (by omega)

/-- Every row construction satisfying the window conditions gives a legal
periodic path, with the specified dilation, excursion count and extrema. -/
theorem period :
    ∃ (q : Row.Path (e+1+(r+2))) (w : ℕ), q.Period w ρ ∧ q.Band (e+1) (r+2) a g ∧
      q.excursions (e+1) 0 w = N ∧ q.U 0 (e+1) (r+2) = a * q.M 0 (e+1) ∧
      ∃ t, t < w ∧ q.U t (e+1) (r+2) = a*g*q.M t (e+1) := by
  obtain ⟨p, bounds, first, count, t, ht, peak⟩ := rows.concatenate rows.length le_rfl
  have c := p.circuit rows.dilation rows.positive rows.scale (rows.b_scale e (by omega))
  refine ⟨c.path, p.w, c.period, c.band le_rfl bounds,
    (p.excursions c _).trans (count _ first), ?_, t, ht, ?_⟩
  · rw [c.U_eq p.length le_rfl, c.M_eq p.length (by omega), p.start,
      rows.frame_high _ (Nat.zero_le _), rows.frame_low (Nat.zero_le _)]
  · rw [c.U_eq ht le_rfl, c.M_eq ht (by omega), peak,
      rows.frame_high _ rows.length, rows.frame_low (Nat.zero_le _), rows.m_hit, mul_assoc]

end Rows
end
end Transition.Window
