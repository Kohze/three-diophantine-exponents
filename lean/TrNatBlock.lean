import TrNatBase

/-!
# Local control of the two bottom sums and the full height

The last-hit chain is evaluated at the coefficient g−3, including the
empty chain when r = 0. No condition on the least moving rank is needed
for the two-sided growth estimate or the upper bound on the new residual.
-/

namespace Transition.Natural

open Row Row.Path

variable {ℓ r N s e t h : ℕ} {a g A G L : ℝ} {q : Row.Path (ℓ+1+(r+2))}

theorem first_two (near : Near r a g A G) (hl : 0 < ℓ) (per : q.Period N L)
    (band : q.Band (ℓ+1) (r+2) a g) (start : q.Start (ℓ+1) s)
    (late : 2*N*r ≤ s) :
    (g-3)*q.M (s+1) (ℓ+1) ≤ q.U (s+1) (ℓ+1) 2 := by
  obtain ⟨z,ht,_⟩ := per.chain (r := r) le_rfl start (b:=0) (by omega)
  have ha : 1 < a := by linarith only [near.lo, near.height, near.large]
  have hg : 1 ≤ g := by linarith only [near.ratioLo, near.large]
  have hv : 0 < g-3 := by linarith only [near.ratioLo, near.large]
  let c := z.ledger hl start.dim ha band
  have admiss : ∀ i, i < r → cap g (g-3) i ≤ a := fun _ hi =>
    ((cap_mono hg hv.le) hi).le.trans near.bound
  have h : (g-3)*c.M r ≤ c.U r := by
    linarith only [c.ledger hg hv admiss, c.residual_sum,
      mul_le_mul_of_nonneg_right near.bound c.start_pos.le]
  change (g-3)*z.mass r ≤ z.top r at h
  rw [z.top_last, Trace.mass, ht] at h
  exact h

private theorem numeric (near : Near r a g A G) {X Y P V T : ℝ}
    (xp : 0 < X) (pp : 0 ≤ P) (rise : (g-4)*X ≤ Y-P)
    (entry : a*Y ≤ T) (exit : T ≤ V+Y) (capV : V ≤ a*g*X) :
    (G-8)*X ≤ Y ∧ Y ≤ (G+8)*X ∧ P ≤ 8*X ∧
    A*G/8*X ≤ X+V ∧ Y+T ≤ 8*A*G*X := by
  have hg : 63 ≤ g := by linarith only [near.ratioLo, near.large]
  have gbound : g-3 ≤ a := by
    have hm := (cap_mono (by linarith : 1 ≤ g) (by linarith : 0 ≤ g-3)).monotone
      (Nat.zero_le r)
    rw [cap_zero] at hm
    exact hm.trans near.bound
  have ha : 1 < a := by linarith only [gbound,hg]
  have ag : a*g ≤ (a-1)*(g+2) := by linarith only [gbound,hg]
  have gain : (a-1)*Y ≤ V := by linarith only [entry, exit]
  have yu : Y ≤ (g+2)*X := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
    linarith only [gain, capV, mul_le_mul_of_nonneg_right ag xp.le]
  have yl : (G-8)*X ≤ Y := by
    linarith only [pp, rise, mul_le_mul_of_nonneg_right near.ratioLo xp.le, xp]
  have upper : Y ≤ (G+8)*X := by
    linarith only [yu, mul_le_mul_of_nonneg_right near.ratioHi xp.le, xp]
  refine ⟨yl,upper,by linarith only [yu,rise,xp],?_,?_⟩
  · have lo : A/4 ≤ a-1 := by linarith only [near.lo, near.height, near.large]
    have hi : G/2*X ≤ Y := by
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [near.large]) xp.le) yl
    have nn : 0 ≤ G/2*X := mul_nonneg (by linarith only [near.large]) xp.le
    linarith only [mul_le_mul lo hi nn (sub_pos.mpr ha).le, gain, xp]
  · have gp : 0 ≤ G := by linarith only [near.large]
    have ap : 1 ≤ A := by linarith only [near.height, near.large]
    have y2 : Y ≤ 2*G*X := upper.trans
      (mul_le_mul_of_nonneg_right (by linarith only [near.large]) xp.le)
    have h₀ : a*g ≤ (2*A)*(2*G) := mul_le_mul near.hi
      (by linarith only [near.ratioHi,near.large]) (by linarith) (by linarith)
    have h₁ := mul_le_mul_of_nonneg_right h₀ xp.le
    have h₂ := mul_le_mul_of_nonneg_right ap (mul_nonneg gp xp.le)
    linarith only [h₁,h₂,y2,capV,exit]

/-- Estimates between one selected start and the next. The index e is
the row just after the selected top run, before any bottom entry moves.
In this zero-based indexing a mark means h < ℓ. -/
theorem block_bounds (near : Near r a g A G) (hl : 0 < ℓ) (per : q.Period N L)
    (band : q.Band (ℓ+1) (r+2) a g) (b : q.Block ℓ s e t h)
    (late : 2*N*r ≤ s) :
    (G-8)*q.M (s+1) (ℓ+1) ≤ q.M (t+1) (ℓ+1) ∧
    q.M (t+1) (ℓ+1) ≤ (G+8)*q.M (s+1) (ℓ+1) ∧
    q.M (t+1) ℓ ≤ 8*q.M (s+1) (ℓ+1) ∧
    (h < ℓ → q.M (s+1) (ℓ+1)/2 ≤ q.M (t+1) ℓ) ∧
    (¬h < ℓ → q.M (t+1) ℓ = q.M (s+1) ℓ) ∧
    q.M e ℓ = q.M (s+1) ℓ ∧
    A*G/8*q.M (s+1) (ℓ+1) ≤ q.M e (ℓ+1) + q.U e (ℓ+1) (r+2) ∧
    ∀ u, s+1 ≤ u → u ≤ t+1 →
      q.M u (ℓ+1)+q.U u (ℓ+1) (r+2) ≤ 8*A*G*q.M (s+1) (ℓ+1) := by
  have two := first_two near hl per band b.start late
  have rise : (g-4)*q.M (s+1) (ℓ+1) ≤ q.M (t+1) (ℓ+1) - q.M (t+1) ℓ := by
    linarith only [two, b.second_le, b.start.residual, b.next.residual,
      q.M_nonneg (s+1) (show ℓ ≤ ℓ+1+(r+2) by omega),
      q.mono (Nat.le_succ_of_le b.bound) (ℓ+1)]
  have out : q.U (t+1) (ℓ+1) (r+2) ≤ q.U e (ℓ+1) (r+2) + q.M (t+1) (ℓ+1) := by
    linarith only [b.top_growth (by omega : 1 ≤ r+2), b.next.residual,
      q.M_nonneg (t+1) (show ℓ ≤ ℓ+1+(r+2) by omega),
      q.pos e (ℓ+1) (by omega)]
  obtain ⟨lo,hi,pp,lower,upper⟩ := numeric near b.start.total_pos
    (q.M_nonneg _ (by omega)) rise (band (t+1)).1 out (b.peak band)
  refine ⟨lo,hi,pp,?_,fun hh => b.fixed_prefix (by omega),?_,?_,?_⟩
  · intro hh
    have old : q.X (s+1) ℓ ≤ q.M (t+1) ℓ := by
      obtain ⟨i,hi⟩ : ∃ i, i+1 = ℓ := ⟨ℓ-1, by omega⟩
      have h₀ := b.shift_index (i:=i) (by omega) (by omega)
      rw [hi] at h₀
      exact h₀.trans (M_index _ (by omega) (by omega))
    rw [q.M_succ]
    linarith only [old, q.M_mono (Nat.succ_le_succ b.start_lt.le) ℓ]
  · exact q.M_frozen b.lt fun v hv hv' =>
      Nat.le_trans (Nat.le_succ _) (b.top v hv hv')
  · rw [b.bottom]
    exact lower
  · intro u _ hu
    exact (add_le_add (q.M_mono hu _) (q.U_mono hu _ _)).trans upper

end Transition.Natural
