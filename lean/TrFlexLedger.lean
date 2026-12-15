import TrPressure

/-!
# A sharper terminal estimate for a single residual coordinate

Stop the ledger one step early, with terminal coefficient 1 + g v.
The last gap can then be charged at its full cost a ≥ 1 + g. The
residual at the terminal row is unrestricted.
-/

namespace Transition.Ledger

open Finset

variable {a g R P M E : ℝ} {r : ℕ}

private def initial (c : Ledger a g r) (s : ℕ) (hs : s ≤ r) : Ledger a g s where
  M := c.M
  P := c.P
  U := c.U
  H := c.H
  mass i hi := c.mass i (hi.trans hs)
  residual i hi := c.residual i (hi.trans hs)
  init := c.init
  gap i hi := c.gap i (hi.trans_le hs)
  cost i hi := c.cost i (hi.trans_le hs)
  link i hi := c.link i (hi.trans_le hs)

private theorem next (g v : ℝ) (i : ℕ) :
    cap g (1+g*v) i = cap g v (i+1) := by
  induction i with
  | zero => rw [cap_zero, cap_rec, cap_zero]
  | succ i ih => rw [cap_rec, ih, cap_rec g v (i+1)]

/-- A common residual before the final link suffices. For the application,
P = R M is the residual at a distinguished intermediate start. -/
theorem flex (c : Ledger a g r) (b : Target r g R R) (hr : 0 < r)
    (ha : cap g (g - ((r+1 : ℝ)*R-R)) r ≤ a)
    (hc : ∀ i, i < r → c.P i = P) (hp : P = R*M) (hm : c.M (r-1) ≤ M)
    (hu : c.U r ≤ g*c.M r - E) :
    E + c.M r - g*M ≤ (r:ℝ)*(g-1)*P := by
  let D := (r+1 : ℝ)*R-R
  have gd : 0 ≤ D := b.pos
  have hg : 1 ≤ g := by linarith only [b.scale]
  have gp : 0 < g := zero_lt_one.trans_le hg
  have hv : 1 ≤ g-D := by
    unfold D
    linarith only [b.scale, b.small]
  have hv' : 0 < 1+g*(g-D) :=
    add_pos zero_lt_one (mul_pos gp (zero_lt_one.trans_le hv))
  have mono := (cap_mono hg (zero_lt_one.trans_le hv).le).monotone
  have ge : 1+g ≤ a := by
    have h := (mono (show 1 ≤ r from hr)).trans ha
    rw [cap_rec, cap_zero] at h
    exact (add_le_add le_rfl (le_mul_of_one_le_right gp.le hv)).trans h
  have admiss : ∀ i, i < r-1 → cap g (1+g*(g-D)) i ≤ a := by
    intro i hi
    rw [next]
    exact (mono (by omega)).trans ha
  have h := (initial c (r-1) (by omega)).ledger hg hv' admiss
  change a*c.M 0 + (∑ i ∈ range (r-1), c.P i) + (1+g*(g-D))*c.M (r-1)
    ≤ cap g (1+g*(g-D)) (r-1)*c.M 0 + c.U (r-1) at h
  have hs : (∑ i ∈ range (r-1), c.P i) = ((r:ℝ)-1)*P := by
    calc
      _ = ∑ _i ∈ range (r-1), P :=
        sum_congr rfl fun i hi => hc i (by have := mem_range.mp hi; omega)
      _ = _ := by simp [Nat.cast_sub hr]
  rw [hs, next, Nat.sub_add_cancel hr] at h
  have last : r-1 < r := by omega
  have link := c.link (r-1) last
  have cost := c.cost (r-1) last
  rw [Nat.sub_add_cancel hr, hc _ last] at link
  rw [Nat.sub_add_cancel hr] at cost
  have h₀ := mul_le_mul_of_nonneg_right ha c.start_pos.le
  have h₁ := mul_le_mul_of_nonneg_right ge (c.gap _ last)
  have h₂ := mul_le_mul_of_nonneg_left cost (show 0 ≤ 1+g by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hm
    (mul_nonneg gp.le (show 0 ≤ 1+D by linarith))
  change cap g (g-D) r * c.M 0 ≤ _ at h₀
  have penalty : g*D*M = (r:ℝ)*g*P := by
    unfold D
    rw [hp]
    ring
  linarith only [h, link, hu, h₀, h₁, h₂, h₃, penalty]

end Transition.Ledger
