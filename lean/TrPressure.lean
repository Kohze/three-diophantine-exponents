import TrLedger

namespace Transition.Ledger

variable {a g R l p y : ℝ} {r : ℕ} (c : Ledger a g r)

/-- Lower bound parameters. The charge D is the lost coefficient of g^r. -/
structure Target (r : ℕ) (g R l : ℝ) : Prop where
  scale : 15/8 ≤ g
  pos : 0 ≤ (r+1 : ℝ)*R-l
  small : (r+1 : ℝ)*R-l ≤ 1/8
  tiny : 2*((r+1 : ℝ)*R-l)*g^r < 1

/-- Substitution at the *claimed* coefficient avoids estimating the sign of
the smaller adjusted coefficient u - r p. -/
theorem pressure (b : Target r g R l)
    (ha : cap g (g - ((r+1 : ℝ)*R-l)) r ≤ a)
    (hc : c.Regular) (hp : c.P r = p*c.M r) (hu : c.U r ≤ (g-p+y)*c.M r) :
    (r+1 : ℝ)*(p-R) ≤ y-l ∧
    ((r+1 : ℝ)*(p-R) = y-l → a = cap g (g - ((r+1 : ℝ)*R-l)) r) := by
  let D := (r+1 : ℝ)*R-l
  have hv : 0 < g-D := by
    have := b.scale
    have := b.small
    unfold D
    linarith
  have hd : 0 ≤ D := b.pos
  have h := c.ledger (by linarith [b.scale]) hv
    (admissible b.scale b.small ha (show g-D ≤ g+1 by linarith))
  rw [c.regular_sum hc, hp] at h
  have hm := mul_le_mul_of_nonneg_right ha c.start_pos.le
  unfold D at h
  constructor
  · by_contra! hbad
    linarith only [mul_lt_mul_of_pos_right hbad c.last_pos, hu, h, hm]
  · intro he
    apply le_antisymm _ ha
    by_contra! hbad
    linarith only [congrArg (fun z : ℝ => z*c.M r) he, hu, h,
      mul_lt_mul_of_pos_right hbad c.start_pos]

theorem comparison (b : Target r g R l)
    (ha : cap g (g - ((r+1 : ℝ)*R-l)) r ≤ a)
    (hc : c.Regular) (hp : c.P r = p*c.M r) (hu : c.U r ≤ (g-p+y)*c.M r)
    (lower : p+y ≥ R+l ∨ ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ*p ≥ 1-y ∧ ρ*R = 1-l) :
    l ≤ y ∧ p ≤ R+(y-l) ∧ (p=R → y=l → a=cap g (g-((r+1 : ℝ)*R-l)) r) := by
  obtain ⟨hb,he⟩ := c.pressure b ha hc hp hu
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have small : l ≤ y := by
    by_contra! hy
    have hpr : p < R := by
      by_contra! hz
      nlinarith only [hb,hy,hz,hr]
    rcases lower with hlo|⟨ρ,hρ,hh,hh'⟩
    · linarith
    · nlinarith
  refine ⟨small, ?_, ?_⟩
  · by_contra! ht
    have hx : p-R ≥ 0 := by linarith
    linarith only [ht,hb,mul_nonneg hr hx]
  · intro h1 h2
    exact he (by rw [h1,h2];ring)

theorem one_residual (b : Target r g R R) (hr : 0 < r)
    (ha : cap g (g - ((r+1 : ℝ)*R-R)) r ≤ a)
    (hc : c.Regular) (hp : c.P r = p*c.M r) (hu : c.U r ≤ (g-p+y)*c.M r)
    (lower : p+y ≥ R+R ∨ ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ*p ≥ 1-y ∧ ρ*R = 1-R)
    (hyp : y ≤ p) :
    p = R ∧ y = R ∧ a=cap g (g-((r+1 : ℝ)*R-R)) r := by
  obtain ⟨hl,_,he⟩ := c.comparison b ha hc hp hu lower
  have hb := (c.pressure b ha hc hp hu).1
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hpr : p = R := by
    by_contra h
    have hh : 0 < p-R := sub_pos.mpr (lt_of_le_of_ne (hl.trans hyp) (Ne.symm h))
    linarith only [hb,hyp,mul_pos hr' hh]
  have hyy : y = R := by linarith
  exact ⟨hpr,hyy,he hpr hyy⟩

end Transition.Ledger
