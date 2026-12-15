import TrExtract
import TrRowPeriod

namespace Transition.Row.Path
open Transition.Ledger

noncomputable section

variable {n ℓ r N s e t h : ℕ} {a g R l L ρ : ℝ} {q : Path n}

/-- Given a long enough history, extract a chain directly from a periodic row. -/
theorem Period.chain (per : q.Period N L) (hd : ℓ+1+(r+2) ≤ n) {b : ℕ}
    (ht : q.Start (ℓ+1) t) (late : b+2*N*r ≤ t) :
    ∃ z : Trace q ℓ r, z.S r = t ∧ b ≤ z.S 0 :=
  Trace.extract ht late hd fun _ _ hi hw hn => per.prev (by omega) hi hw hn

/-- Sharp global bound without a limit hypothesis or a rank-attainment assumption. -/
theorem Period.universal (per : q.Period N L) (hℓ : 0 < ℓ) (hd : ℓ+1+(r+2) ≤ n)
    (hg : 1 ≤ g) (band : q.Band (ℓ+1) (r+2) a g) :
    a ≤ cap g g r ∧ (0 < r ∨ 1 < ℓ → 1 < a → a < cap g g r) := by
  by_cases ha : 1 < a
  · obtain ⟨s,e,t,late,w⟩ := per.deep hℓ (by omega) (0+2*N*r)
    obtain ⟨z,ht,_⟩ := per.chain hd w.start late
    let c := z.ledger hℓ (by omega) ha band
    have hu : c.U r ≤ g * c.M r := by
      change z.top r ≤ g*z.mass r
      unfold Trace.mass
      rw [z.top_last,ht]
      exact w.u_bound hℓ (by omega) ha band
    refine ⟨c.universal hg hu, fun hx _ => c.strict hg hu ?_⟩
    rcases hx with hr|hm
    · exact Or.inl hr
    right
    change z.top r < g*z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact w.strict_bound hm (by omega) ha band
  · have hu : g ≤ cap g g r := by
      simpa only [cap_zero] using
        (cap_mono hg (by linarith : 0 ≤ g)).monotone (Nat.zero_le r)
    exact ⟨by linarith, fun _ h => (ha h).elim⟩

/-- Either the ratio parameter is on the left arc or the given period scale is capped. -/
def Regime (g R l L ρ : ℝ) : Prop :=
  g = 2-R-l ∨ (L ≤ ρ ∧ ρ*R = 1-l)

theorem Block.floor (w : q.Block ℓ s e t h) (per : q.Period N L)
    (ha : 1 < a) (band : q.Band (ℓ+1) (r+2) a g) (reg : Regime g R l L ρ) :
    q.p ℓ s + q.y ℓ s t h ≥ R+l ∨
      ∃ x : ℝ, 1 ≤ x ∧ x*q.p ℓ s ≥ 1-q.y ℓ s t h ∧ x*R = 1-l := by
  rcases reg with he|⟨hc,he⟩
  · left
    linarith only [w.lower (by omega) ha band, he]
  · right
    refine ⟨ρ,per.dilation.le.trans hc,?_,he⟩
    apply le_of_mul_le_mul_right _ w.start.total_pos
    rw [mul_assoc, w.start.p_mul, ← w.start.shift_total]
    exact (w.residual_cap per).trans (mul_le_mul_of_nonneg_right hc
      (q.M_nonneg _ (by have := w.start.dim; omega)))

theorem Block.prefix_data (w : q.Block ℓ s e t h) (per : q.Period N L)
    (hh : h+1 < ℓ) (hd : ℓ+1+(r+2) ≤ n)
    (b : Target r g R l) (ha : 1 < a) (band : q.Band (ℓ+1) (r+2) a g)
    (good : cap g (g - ((r+1 : ℝ)*R-l)) r ≤ a)
    (reg : Regime g R l L ρ) (late : 2*N*r ≤ s) :
    l ≤ q.y ℓ s t h ∧ q.p ℓ s ≤ R + (q.y ℓ s t h-l) ∧ 2*q.y ℓ s t h ≤ q.p ℓ s ∧
    (q.p ℓ s=R → q.y ℓ s t h=l → a=cap g (g-((r+1 : ℝ)*R-l)) r) := by
  obtain ⟨z,ht,_⟩ := per.chain hd w.start (b:=0) (by omega)
  have hl : 0 < ℓ := by omega
  let c := z.ledger hl w.start.dim ha band
  have hp : c.P r = q.p ℓ s * c.M r := by
    change z.res r = _ * z.mass r
    unfold Trace.mass Trace.res
    rw [ht, w.start.p_mul]
  have hu : c.U r ≤ (g - q.p ℓ s + q.y ℓ s t h) * c.M r := by
    change z.top r ≤ _ * z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact (div_le_iff₀ w.start.total_pos).mp (w.upper (by omega) ha band)
  have hr : c.Regular := by
    refine c.deep_regular b.scale b.small good ?_ (z.crosses hl w.start.dim ha band) b.tiny
    change 2*z.top r ≤ 2*g*z.mass r - z.res r
    unfold Trace.mass Trace.res
    rw [z.top_last,ht]
    exact w.deep_bound hh (by omega) ha band
  obtain ⟨a1,a2,a3⟩ := c.comparison b good hr hp hu (w.floor per ha band reg)
  exact ⟨a1,a2,w.y_half hh,a3⟩

end
end Transition.Row.Path
