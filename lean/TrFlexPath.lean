import TrFlexRatio
import TrFlexLedger

/-!
# A necessary dilation interval in codimension two

At consecutive marked returns the residual grows by a factor between ρ and
ρ+r(g−1). To prove the upper bound we use the last move of coordinate zero
in the intervening segment. The anchor associated with that move may precede
the initial mark, in which case monotonicity of the residual suffices.
-/

namespace Transition

open Transition.Row Transition.Row.Path Transition.Ledger

noncomputable section

variable {n N r s e t i j k c : ℕ} {a g L R ρ : ℝ} {q : Row.Path n}

namespace Flex

def ceiling (r : ℕ) (g ρ : ℝ) : ℝ := ρ + (r : ℝ)*(g-1)

def history (N r : ℕ) : ℕ := 2*N + 2*N*r + 2*N*r

namespace Setup

variable (d : Setup q N r a g L R ρ)
include d

theorem ceiling_ge : ρ ≤ ceiling r g ρ :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith [d.target.scale]))

theorem ceiling_pos : 0 < ceiling r g ρ := (zero_lt_one.trans d.large).trans_le d.ceiling_ge

theorem force (w : q.Block 1 s e t 0) (late : history N r ≤ s)
    (hm : Mark q r g R s) : q.M (t+1) 1 = ρ*q.M (s+1) 1 := by
  unfold history at late
  obtain ⟨h₁,h₂⟩ := d.exact_mark w (by omega) hm
  rw [h₂, h₁, ← mul_assoc, d.root]

/-- In a block with a single residual entry, E is exactly the loss in
the bound for the first two top entries. -/
theorem loss_bound (w : q.Block 1 s e t 0) :
    q.U (s+1) 2 2 ≤ g*q.M (s+1) 2 - q.E 1 s t 0 := by
  have h := (div_le_iff₀ w.start.total_pos).mp (w.upper (by omega) d.ha d.band)
  rw [add_mul, sub_mul, w.start.p_mul, w.start.y_mul] at h
  have h₁ : q.M (s+1) 1 = q.X (s+1) 0 := q.U_one _ _
  linarith only [h, h₁]

/-- Every return is bounded in terms of a marked start at or before it. -/
theorem return_bound (w : q.Block 1 s e t 0) (late : history N r ≤ s) :
    ∃ i, i ≤ s ∧ Mark q r g R i ∧ q.M (t+1) 1 ≤ ceiling r g ρ * q.M (i+1) 1 := by
  by_cases hm : Mark q r g R s
  · refine ⟨s, le_rfl, hm, ?_⟩
    rw [d.force w late hm]
    exact mul_le_mul_of_nonneg_right d.ceiling_ge
      (q.M_nonneg _ (by have := d.hd; omega))
  unfold history at late
  obtain ⟨z,ht,hz⟩ := d.per.chain d.hd w.start late
  obtain ⟨i,hlate,his,mark,common,penult,hD⟩ := d.anchor w hm z ht hz
  refine ⟨i, his.le, mark, ?_⟩
  obtain ⟨j,k,b⟩ := mark.1
  have hP := (d.exact_mark b hlate mark).1
  let c := z.ledger (by omega) w.start.dim d.ha d.band
  have hu : c.U r ≤ g*c.M r - q.E 1 s t 0 := by
    change z.top r ≤ g*z.mass r - _
    rw [z.top_last, Trace.mass, ht]
    exact d.loss_bound w
  have h := c.flex d.target d.hr d.good common rfl penult hu
  change q.E 1 s t 0 + z.mass r - g*q.M (i+1) 2 ≤ _ at h
  rw [Trace.mass, ht, Path.E] at h
  have hx : q.M (s+1) 1 = q.X (s+1) 0 := q.U_one _ _
  rw [← hx] at h
  rw [hP, ceiling]
  linarith only [h, hD, congrArg (fun z : ℝ => z*q.M (i+1) 2) d.ratio,
    congrArg (fun z : ℝ => z*q.M (i+1) 2) d.root]

theorem consecutive (hs : Mark q r g R s) (ht : Mark q r g R t)
    (late : history N r ≤ s) (hst : s < t)
    (gap : ∀ i, s < i → i < t → ¬Mark q r g R i) :
    ρ*q.M (s+1) 1 ≤ q.M (t+1) 1 ∧ q.M (t+1) 1 ≤ ceiling r g ρ * q.M (s+1) 1 := by
  obtain ⟨e,u,b⟩ := hs.1
  have hut : u ≤ t := le_of_not_gt fun h => (not_le_of_gt hst) (b.no_skip ht.selected h)
  refine ⟨(d.force b late hs).ge.trans (q.M_mono (Nat.succ_le_succ hut) _), ?_⟩
  obtain ⟨v,hsv,hvu,hv⟩ := b.attained
  obtain ⟨z,hvz,hzt,hz,last⟩ := last_in (fun i => q.j i = 0) (hvu.trans hut) hv
  have hd := d.hd
  have hn : 2*N ≤ z := by unfold history at late; omega
  obtain ⟨i,j,k,h,hiz,hzk,w,_⟩ :=
    d.per.around (ℓ:=1) (v:=z) (by omega) (by omega) hn
  have h0 := w.minimum z hiz hzk
  have hh : h = 0 := by omega
  subst h
  have hkt : k ≤ t := le_of_not_gt fun h =>
    (not_le_of_gt (hiz.trans_le hzt)) (w.no_skip ht.selected h)
  have hsi := w.no_skip hs.selected (by omega)
  have same : q.M (t+1) 1 = q.M (k+1) 1 := by
    apply q.M_frozen (Nat.succ_le_succ hkt)
    intro l hl hlt
    have := last l (by omega) (by omega)
    omega
  obtain ⟨l,hli,hl,high⟩ := d.return_bound w (late.trans hsi)
  have hls : l ≤ s := le_of_not_gt fun h => gap _ h (by omega) hl
  rw [same]
  exact high.trans (mul_le_mul_of_nonneg_left (q.M_mono (Nat.succ_le_succ hls) _)
    d.ceiling_pos.le)

/-- Multiply over the successive marks. The exponent is positive because
the terminal mark is strictly later than the initial one. -/
theorem span (hs : Mark q r g R s) (ht : Mark q r g R t)
    (late : history N r ≤ s) (hst : s < t) :
    ∃ j : ℕ, 0 < j ∧ ρ^j * q.M (s+1) 1 ≤ q.M (t+1) 1 ∧
      q.M (t+1) 1 ≤ (ceiling r g ρ)^j * q.M (s+1) 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨i,hsi,hit,hi,gap⟩ :=
      last_in (Mark q r g R) (show s ≤ t-1 by omega) hs
    obtain ⟨low,high⟩ := d.consecutive hi ht (late.trans hsi) (by omega)
      (fun j hj hj' => gap j hj (by omega))
    rcases hsi.eq_or_lt with he|h
    · subst i
      exact ⟨1, Nat.one_pos, by simpa only [pow_one] using low,
        by simpa only [pow_one] using high⟩
    obtain ⟨j,_,hj,hj'⟩ := ih i (by omega) hi h
    refine ⟨j+1, Nat.succ_pos _, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hj (zero_lt_one.trans d.large).le).trans low
    · rw [pow_succ', mul_assoc]
      exact high.trans (mul_le_mul_of_nonneg_left hj' d.ceiling_pos.le)

theorem necessary :
    ∃ j : ℕ, 0 < j ∧ ρ^j ≤ L ∧ L ≤ (ceiling r g ρ)^j := by
  obtain ⟨s,late,hs⟩ := d.marks (history N r)
  have hn := d.per.length
  obtain ⟨j,hj,hlo,hhi⟩ := d.span hs (hs.translate d.per) late (by omega)
  have hd := d.hd
  have eq : q.M (s+N+1) 1 = L*q.M (s+1) 1 := by
    rw [show s+N+1 = s+1+N by omega, d.per.M_scale _ (show 1 ≤ n by omega)]
  rw [eq] at hlo hhi
  have hp := q.M_pos (s+1) (show 0 < n by omega)
  exact ⟨j, hj, le_of_mul_le_mul_right hlo hp, le_of_mul_le_mul_right hhi hp⟩

end Setup
end Flex

/-- Every optimum period with two lower coordinates obeys the dilation
interval constraint. The upper endpoint includes the full factor g−1. -/
theorem two_dilation_necessary (hr : 0 < r) (ready : Ready r 2 ρ)
    (z : Realized 1 r (leftArc 1 r ρ) (ratio 1 ρ) L c) :
    ∃ j : ℕ, 0 < j ∧ ρ^j ≤ L ∧ L ≤ (ρ + (r : ℝ)*(ratio 1 ρ - 1))^j := by
  obtain ⟨_,q,N,per,band,_⟩ := z
  obtain ⟨hρ,_,wide⟩ := cutoff_spec ready.1
  obtain ⟨rp,_,lp,leR,hroot,hsum,_⟩ := masses (by omega : 0 < 1) (by linarith : 0 < ρ)
  have he : leastMass 1 ρ = remMass 1 ρ := by simpa [geom] using hsum
  obtain ⟨target,small⟩ := wide.target rp lp leR hroot (g := ratio 1 ρ)
    le_rfl (ratio_bounds (by omega : 0 < 1) hρ.le).2.le
  rw [he] at target small hroot
  have hgood : cap (ratio 1 ρ) (ratio 1 ρ - ((r+1 : ℝ)*remMass 1 ρ-remMass 1 ρ)) r ≤
      leftArc 1 r ρ := by
    unfold leftArc Window.value Window.loss
    rw [he]
  have ha : 1 < leftArc 1 r ρ := by
    have hp : 1 < ratio 1 ρ - ((r+1 : ℝ)*remMass 1 ρ-remMass 1 ρ) := by
      linarith only [target.scale,target.small]
    have h := (cap_mono (by linarith [target.scale] : 1 ≤ ratio 1 ρ)
      (zero_lt_one.trans hp).le).monotone (Nat.zero_le r)
    rw [cap_zero] at h
    exact (hp.trans_le h).trans_le hgood
  have d : Flex.Setup q N r (leftArc 1 r ρ) (ratio 1 ρ) L (remMass 1 ρ) ρ :=
    ⟨per, hr, le_rfl, ha, band, target, small, hgood, hroot,
      by unfold ratio; rw [he], rp, by linarith⟩
  exact d.necessary

end
end Transition
