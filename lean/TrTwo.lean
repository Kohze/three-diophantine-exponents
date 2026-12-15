import TrBound

namespace Transition.Row.Path
open Transition.Ledger

variable {n ℓ r N s e t h : ℕ} {a g R L ρ : ℝ} {q : Path n}

/-- The next move of the smallest coordinate after any selected start has a
block. That block starts no earlier, with the same smallest entry. -/
theorem Period.next_zero (per : q.Period N L) (hd : ℓ+2 < n)
    (sel : q.Selected ℓ s) (late : 2*N ≤ s) :
    ∃ i j k, s ≤ i ∧ q.Block ℓ i j k 0 ∧ q.X (i+1) 0 = q.X (s+1) 0 := by
  obtain ⟨v,hv,_,hv'⟩ := per.moves (s+1) (i:=0) (by omega)
  obtain ⟨w,hsw,_,hw,first⟩ := first_in (fun i => q.j i = 0) hv hv'
  obtain ⟨i,j,k,h,hi,hk,b,_⟩ := per.around (v:=w) hd (by omega) (by omega)
  have he := b.minimum w hi hk
  have hzero : h=0 := by omega
  subst h
  have hsi : s ≤ i := by
    by_contra! h
    obtain ⟨hs,u,hsu,hu,hu'⟩ := sel
    have hj : j ≤ s := (le_of_not_gt fun h' => (not_lt_of_ge (b.top s h h')) hs.1)
    have huw : u < w := by
      by_contra! h'
      have := hu' w hsw h'
      omega
    exact (not_lt_of_ge hu) (b.gap u (by omega) (by omega))
  exact ⟨i,j,k,hsi,b,q.frozen (by omega) fun v hv hv' =>
    Ne.symm (first _ hv (by omega))⟩

theorem Trace.initial_selected (z : Trace q ℓ r) (hr : 0 < r) :
    q.Selected ℓ (z.S 0) := by
  have w := z.runs 0 hr
  obtain ⟨u,h1,h2,h3⟩ := w.hit
  exact ⟨w.start,u,h1,by omega,fun v hv hu => w.top _ hv (by omega)⟩

/-- In codimension two a small first residual can be passed forward to
the next return of rank zero. -/
theorem Period.small_return (per : q.Period N L) (hr : 0 < r)
    (hd : 1+1+(r+2) ≤ n) (b : Target r g R R) (ha : 1 < a)
    (band : q.Band (1+1) (r+2) a g)
    (good : cap g (g - ((r+1 : ℝ)*R-R)) r ≤ a) :
    ∃ i j k, 2*N*r ≤ i ∧ q.Block 1 i j k 0 ∧
       q.M (i+1) 1 ≤ ((r+1 : ℝ)*R-R)*g^r*q.M (i+1) (1+1) := by
  obtain ⟨s,e,t,late,w⟩ := per.deep (ℓ:=1) (by omega) (by omega) (2*N+2*N*r+2*N*r)
  obtain ⟨z,ht,hz⟩ := per.chain hd w.start late
  let c := z.ledger (by omega) w.start.dim ha band
  have hu : c.U r ≤ g * c.M r := by
    change z.top r ≤ g*z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact w.u_bound (by omega) (by omega) ha band
  have small := c.first_small b.scale b.small good hu hr
  obtain ⟨i,j,k,hi,bb,he⟩ :=
    per.next_zero (by omega) (z.initial_selected hr) (by omega)
  refine ⟨i,j,k,by omega,bb,?_⟩
  have hp := mul_nonneg b.pos (pow_nonneg (by linarith [b.scale] : 0 ≤ g) r)
  calc
    _ = c.P 0 := by
      change q.M (i+1) 1 = q.M (z.S 0+1) 1
      simpa only [M,U_one] using he
    _ ≤ _ := small
    _ ≤ _ := mul_le_mul_of_nonneg_left (q.M_mono (Nat.succ_le_succ hi) _) hp

/-- The left contact inequality and scale bound, starting directly with
an arbitrary ordered periodic path with two bottom entries. -/
theorem Period.two (per : q.Period N L) (hr : 0 < r)
    (hd : 1+1+(r+2) ≤ n) (b : Target r g R R) (ha : 1 < a)
    (band : q.Band (1+1) (r+2) a g)
    (hs : ((r+1 : ℝ)*R-R)*g^r*(1+(1+((r+1 : ℝ)*R-R))*g^r) < 1)
    (hroot : ρ * R = 1 - R) (reg : Regime g R R L ρ)
    (good : cap g (g - ((r+1 : ℝ)*R-R)) r ≤ a) :
    a = cap g (g - ((r+1 : ℝ)*R-R)) r ∧ ρ ≤ L := by
  obtain ⟨i,j,k,late,w,hp⟩ := per.small_return hr hd b ha band good
  obtain ⟨z,ht,_⟩ := per.chain hd w.start (b:=0) (by omega)
  let c := z.ledger (by omega) w.start.dim ha band
  have hp' : c.P r = q.p 1 i * c.M r := by
    change z.res r = _ * z.mass r
    unfold Trace.mass Trace.res
    rw [ht, w.start.p_mul]
  have hu : c.U r ≤ (g - q.p 1 i + q.y 1 i k 0) * c.M r := by
    change z.top r ≤ _ * z.mass r
    unfold Trace.mass
    rw [z.top_last,ht]
    exact (div_le_iff₀ w.start.total_pos).mp (w.upper (by omega) ha band)
  have hc : c.Regular := by
    refine c.shallow_regular b.scale b.small good ?_
      (z.crosses (by omega) w.start.dim ha band) ?_ hs
    · change z.top r ≤ g*z.mass r
      unfold Trace.mass
      rw [z.top_last,ht]
      exact w.u_bound (by omega) (by omega) ha band
    · change z.res r ≤ _ * z.mass r
      unfold Trace.res Trace.mass
      rwa [ht]
  obtain ⟨h1,h2,h3⟩ := c.one_residual b hr good hc hp' hu
    (w.floor per ha band reg) (w.y_le (by omega))
  refine ⟨h3,?_⟩
  have hmp := w.start.p_mul
  rw [h1] at hmp
  have hmc := w.residual_cap per
  rw [w.start.shift_total, h2, ← hroot, mul_assoc, hmp] at hmc
  exact le_of_mul_le_mul_right hmc (q.M_pos _ (by omega))

end Transition.Row.Path
