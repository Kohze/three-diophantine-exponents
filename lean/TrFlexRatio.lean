import TrSpectrum

/-!
# Marked returns in codimension two

We mark a selected start if its block moves the first coordinate and its
residual is within the small-return bound. The marks are invariant under
scaling. At each sufficiently late mark both the initial and final
residuals are forced. For every other return the previous mark obtained
from its chain occurs after the penultimate link starts.
-/

namespace Transition.Flex

open Transition.Row Transition.Row.Path Transition.Ledger Finset

noncomputable section

variable {n N r s e t i j k : ℕ} {a g L R ρ : ℝ} {q : Row.Path n}

def threshold (r : ℕ) (g R : ℝ) : ℝ := ((r+1 : ℝ)*R-R)*g^r

def Mark (q : Row.Path n) (r : ℕ) (g R : ℝ) (s : ℕ) : Prop :=
  (∃ e t, q.Block 1 s e t 0) ∧ q.M (s+1) 1 ≤ threshold r g R * q.M (s+1) 2

structure Setup (q : Row.Path n) (N r : ℕ) (a g L R ρ : ℝ) : Prop where
  per : q.Period N L
  hr : 0 < r
  hd : 1+1+(r+2) ≤ n
  ha : 1 < a
  band : q.Band (1+1) (r+2) a g
  target : Target r g R R
  hs : ((r+1 : ℝ)*R-R)*g^r*(1+(1+((r+1 : ℝ)*R-R))*g^r) < 1
  good : cap g (g - ((r+1 : ℝ)*R-R)) r ≤ a
  root : ρ * R = 1 - R
  ratio : g = 2-R-R
  pos : 0 < R
  large : 1 < ρ

theorem Mark.selected (h : Mark q r g R s) : q.Selected 1 s := by
  obtain ⟨e, t, b⟩ := h.1
  exact b.selected

theorem Mark.translate (h : Mark q r g R s) (per : q.Period N L) :
    Mark q r g R (s+N) := by
  obtain ⟨e, t, b⟩ := h.1
  have hd := b.start.dim
  refine ⟨⟨_, _, b.translate per⟩, ?_⟩
  rw [show s+N+1 = s+1+N by omega, per.M_scale _ (show 1 ≤ n by omega),
    per.M_scale _ (show 2 ≤ n by omega), mul_left_comm (threshold _ _ _) L]
  exact mul_le_mul_of_nonneg_left h.2 (lt_trans zero_lt_one per.dilation).le

namespace Setup

variable (d : Setup q N r a g L R ρ)
include d

theorem marks (b : ℕ) : ∃ s, b ≤ s ∧ Mark q r g R s := by
  induction b with
  | zero =>
    obtain ⟨s,e,t,_,hb,hp⟩ := d.per.small_return d.hr d.hd d.target d.ha d.band d.good
    exact ⟨s, Nat.zero_le _, ⟨e,t,hb⟩, hp⟩
  | succ b ih =>
    obtain ⟨s, hs, h⟩ := ih
    have hn := d.per.length
    exact ⟨s+N, by omega, h.translate d.per⟩

theorem g_pos : 0 < g := by linarith [d.target.scale]

theorem threshold_nonneg : 0 ≤ threshold r g R :=
  mul_nonneg d.target.pos (pow_nonneg d.g_pos.le r)

theorem threshold_small : threshold r g R < 1-R := by
  have h : 2*threshold r g R < 1 := by
    unfold threshold
    linarith only [d.target.tiny]
  linarith only [h, d.target.scale, d.ratio]

theorem exact_mark (w : q.Block 1 s e t 0) (late : 2*N*r ≤ s) (hm : Mark q r g R s) :
    q.M (s+1) 1 = R*q.M (s+1) 2 ∧ q.M (t+1) 1 = (1-R)*q.M (s+1) 2 := by
  obtain ⟨z,ht,_⟩ := d.per.chain d.hd w.start (b:=0) (by omega)
  let c := z.ledger (by omega) w.start.dim d.ha d.band
  have hp : c.P r = q.p 1 s * c.M r := by
    change z.res r = _ * z.mass r
    unfold Trace.mass Trace.res
    rw [ht, w.start.p_mul]
  have hu : c.U r ≤ (g - q.p 1 s + q.y 1 s t 0) * c.M r := by
    change z.top r ≤ _ * z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact (div_le_iff₀ w.start.total_pos).mp (w.upper (by omega) d.ha d.band)
  have hc : c.Regular := by
    refine c.shallow_regular d.target.scale d.target.small d.good ?_
      (z.crosses (by omega) w.start.dim d.ha d.band) ?_ d.hs
    · change z.top r ≤ g*z.mass r
      unfold Trace.mass
      rw [z.top_last,ht]
      exact w.u_bound (by omega) (by omega) d.ha d.band
    · change z.res r ≤ _ * z.mass r
      unfold Trace.res Trace.mass
      rw [ht]
      exact hm.2
  obtain ⟨h1,h2,_⟩ := c.one_residual d.target d.hr d.good hc hp hu
    (w.floor d.per d.ha d.band (ρ := ρ) (Or.inl d.ratio)) (w.y_le (by omega))
  rw [← w.start.p_mul, h1, w.start.shift_total t 0, h2]
  exact ⟨rfl,rfl⟩

theorem anchor (w : q.Block 1 s e t 0) (not_mark : ¬Mark q r g R s)
    (z : Trace q 1 r) (ht : z.S r = s) (late : 2*N+2*N*r ≤ z.S 0) :
    ∃ i, 2*N*r ≤ i ∧ i < s ∧ Mark q r g R i ∧
      (∀ j, j < r → z.res j = R*q.M (i+1) 2) ∧
      z.mass (r-1) ≤ q.M (i+1) 2 ∧ (1-R)*q.M (i+1) 2 ≤ q.M (s+1) 1 := by
  let c := z.ledger (by omega) w.start.dim d.ha d.band
  have hu : c.U r ≤ g*c.M r := by
    change z.top r ≤ g*z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact w.u_bound (by omega) (by omega) d.ha d.band
  have small : ∀ j, j < r → z.res j ≤ threshold r g R * z.mass 0 := by
    intro j hj
    have h₀ : c.P j ≤ ∑ i ∈ range r, c.P i :=
      single_le_sum (f:=c.P) (fun i hi => (c.residual i (mem_range.mp hi).le).le)
        (mem_range.mpr hj)
    change c.P j ≤ ((r+1 : ℝ)*R-R)*g^r*c.M 0
    linarith only [h₀, hu, c.budget d.target.scale d.target.small d.good]
  have hd := d.hd
  obtain ⟨i,j,k,hi,b,he⟩ := d.per.next_zero (by omega)
    (z.initial_selected d.hr) (by omega)
  have hp : q.M (i+1) 1 = z.res 0 := by
    simpa only [Path.M,U_one,Trace.res] using he
  have hm : Mark q r g R i := by
    refine ⟨⟨_,_,b⟩, ?_⟩
    rw [hp]
    exact (small 0 d.hr).trans (mul_le_mul_of_nonneg_left
      (q.M_mono (Nat.succ_le_succ hi) _) d.threshold_nonneg)
  have his : i < s := by
    by_contra! h
    apply not_mark
    refine ⟨⟨_,_,w⟩, ?_⟩
    have h₀ := z.ordered (Nat.zero_le r) le_rfl
    rw [ht] at h₀
    exact (q.M_mono (Nat.succ_le_succ h) 1).trans
      (hp.le.trans ((small 0 d.hr).trans (mul_le_mul_of_nonneg_left
        (q.M_mono (Nat.succ_le_succ h₀) _) d.threshold_nonneg)))
  have hks : k ≤ s := le_of_not_gt fun h => (not_le_of_gt his) (b.no_skip w.selected h)
  obtain ⟨h₁,h₂⟩ := d.exact_mark b (by omega) hm
  have hj : ∀ l, l < r → z.S l ≤ i := by
    intro l hl
    by_contra! h
    have sel : q.Selected 1 (z.S l) := by
      have hrun := z.runs l hl
      obtain ⟨u,h1,h2,h3⟩ := hrun.hit
      exact ⟨hrun.start,u,h1,by omega,fun v hv hu => hrun.top _ hv (by omega)⟩
    have low : k ≤ z.S l := le_of_not_gt fun h' => (not_le_of_gt h) (b.no_skip sel h')
    have low' : (1-R)*q.M (i+1) 2 ≤ z.res l :=
      h₂.ge.trans (q.M_mono (Nat.succ_le_succ low) _)
    have high := (small l hl).trans (mul_le_mul_of_nonneg_left
      (q.M_mono (Nat.succ_le_succ hi) _) d.threshold_nonneg)
    exact (not_le_of_gt (mul_lt_mul_of_pos_right d.threshold_small b.start.total_pos))
      (low'.trans high)
  have hr := d.hr
  refine ⟨i, by omega, his, hm, ?_, q.M_mono (Nat.succ_le_succ (hj (r-1) (by omega))) _,
    h₂.ge.trans (q.M_mono (Nat.succ_le_succ hks) _)⟩
  intro l hl
  rw [← h₁]
  exact le_antisymm (q.M_mono (Nat.succ_le_succ (hj l hl)) _)
    (hp.le.trans (q.M_mono (Nat.succ_le_succ (z.ordered (Nat.zero_le l) hl.le)) _))

end Setup
end
end Transition.Flex
