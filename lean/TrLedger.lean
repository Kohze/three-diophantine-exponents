import TrBase

namespace Transition
open Finset

variable {a g v : ℝ} {r : ℕ}

theorem cap_zero (g v : ℝ) : cap g v 0 = v := by
  simp [cap, geom]

theorem cap_step (g v : ℝ) (i : ℕ) :
    cap g v (i+1) = cap g v i + (1 + (g - 1)*v) * g^i := by
  unfold cap geom
  rw [sum_range_succ, pow_succ]
  ring

theorem cap_rec (g v : ℝ) (i : ℕ) : cap g v (i+1) = 1 + g * cap g v i := by
  induction i with
  | zero =>
    rw [cap_step, cap_zero, pow_zero]; ring
  | succ i ih =>
    rw [cap_step g v (i+1), pow_succ]
    linear_combination ih - g * cap_step g v i

theorem cap_mono (hg : 1 ≤ g) (hv : 0 ≤ v) : StrictMono (cap g v) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [cap_step]
  have h : 0 < 1+(g-1)*v := by nlinarith
  exact lt_add_of_pos_right _ (mul_pos h (pow_pos (by linarith) _))

theorem cap_pos (hg : 1 ≤ g) (hv : 0 < v) (i : ℕ) : 0 < cap g v i := by
  exact lt_of_lt_of_le (by simpa [cap_zero] using hv : 0 < cap g v 0)
    ((cap_mono hg hv.le).monotone (Nat.zero_le i))

/-- The selected chain. U is the relevant prefix and drops one rank at each link.
H is the top mass added in the intervening lower-rank runs divided by a. -/
structure Ledger (a g : ℝ) (r : ℕ) where
  M : ℕ → ℝ
  U : ℕ → ℝ
  P : ℕ → ℝ
  H : ℕ → ℝ
  mass : ∀ i, i ≤ r → 0 < M i
  residual : ∀ i, i ≤ r → 0 < P i
  init : a * M 0 ≤ U 0
  gap : ∀ i, i < r → 0 ≤ H i
  cost : ∀ i, i < r → M (i+1) ≤ g*M i + H i
  link : ∀ i, i < r → U i + P i + a*H i ≤ M i + U (i+1)

namespace Ledger
variable (c : Ledger a g r)

def Regular : Prop := ∀ i, i < r → c.P i = c.P r

theorem start_pos : 0 < c.M 0 := c.mass 0 (Nat.zero_le _)

theorem last_pos : 0 < c.M r := c.mass r le_rfl

theorem residual_sum : 0 ≤ ∑ i ∈ range r, c.P i :=
  sum_nonneg fun i hi => (c.residual i (mem_range.mp hi).le).le

theorem residual_first (hr : 0 < r) : c.P 0 ≤ ∑ i ∈ range r, c.P i :=
  single_le_sum (f:=c.P) (fun i hi => (c.residual i (mem_range.mp hi).le).le)
    (mem_range.mpr hr)

/-- Back substitution, with the entire sum of residuals retained. -/
theorem ledger (hg : 1 ≤ g) (hv : 0 < v)
    (ha : ∀ i, i < r → cap g v i ≤ a) :
    a*c.M 0 + (∑ i ∈ range r, c.P i) + v*c.M r ≤ cap g v r*c.M 0 + c.U r := by
  have aux : ∀ t, t ≤ r → ∀ i, i + t = r →
      c.U i + (∑ j ∈ range t, c.P (i+j)) + v*c.M r ≤ cap g v t*c.M i + c.U r := by
    intro t
    induction t with
    | zero =>
      intro _ i hi
      simp only [Nat.add_zero] at hi
      subst i
      simp [cap_zero, add_comm]
    | succ t ih =>
      intro ht i h
      have hir : i < r := by omega
      have rec1 := ih (by omega) (i+1) (by omega)
      have rec2 := mul_le_mul_of_nonneg_left (c.cost i hir) (cap_pos hg hv t).le
      have rec3 := mul_le_mul_of_nonneg_right (ha t (by omega)) (c.gap i hir)
      rw [sum_range_succ', cap_rec]
      simp only [← Nat.add_assoc, Nat.add_zero] at *
      have eq : (∑ j ∈ range t, c.P (i+j+1)) = ∑ j ∈ range t, c.P (i+1+j) := by
        apply sum_congr rfl
        intro j _
        congr 1
        omega
      rw [eq]
      linarith only [c.link i hir, rec1, rec2, rec3]
  have b := aux r le_rfl 0 (zero_add _)
  simp only [Nat.zero_add] at b
  linarith only [b,c.init]


theorem universal (hg : 1 ≤ g) (ht : c.U r ≤ g * c.M r) : a ≤ cap g g r := by
  by_contra! h
  have ha : ∀ i, i < r → cap g g i ≤ a := by
    intro i hi
    exact ((cap_mono hg (by linarith)) hi).le.trans h.le
  have w := c.ledger hg (by linarith : 0 < g) ha
  linarith only [w, c.residual_sum, ht, mul_lt_mul_of_pos_right h c.start_pos]

theorem strict (hg : 1 ≤ g) (ht : c.U r ≤ g * c.M r)
    (hx : 0 < r ∨ c.U r < g * c.M r) : a < cap g g r := by
  by_contra! h
  have ha : ∀ i, i < r → cap g g i ≤ a := by
    intro i hi
    exact ((cap_mono hg (by linarith)) hi).le.trans h
  have w := c.ledger hg (by linarith : 0 < g) ha
  have mm := mul_le_mul_of_nonneg_right h c.start_pos.le
  rcases hx with hr|hs
  · linarith only [w, ht, mm, c.residual_first hr, c.residual 0 (Nat.zero_le _)]
  · linarith only [w, hs, mm, c.residual_sum]

theorem regular_sum (hc : c.Regular) :
    (∑ i ∈ range r, c.P i) = (r : ℝ) * c.P r := by
  calc
    _ = ∑ _i ∈ range r, c.P r := sum_congr rfl fun i hi => hc i (mem_range.mp hi)
    _ = _ := by simp

/-- All but the last coefficient are dominated even for v = g+1. -/
theorem admissible {D : ℝ} (hg : 15/8 ≤ g) (hd : D ≤ 1/8)
    (ha : cap g (g-D) r ≤ a) (hv : v ≤ g+1) :
    ∀ i, i < r → cap g v i ≤ a := by
  intro i hi
  have h1 : 1 ≤ g := by linarith
  have hh : cap g v i ≤ cap g (g+1) i := by
    unfold cap
    gcongr
  have hm := hh.trans ((cap_mono h1 (by linarith : 0 ≤ g+1)).monotone
    (show i ≤ r-1 by omega))
  obtain ⟨t, hrt⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
  subst r
  simp only [Nat.add_sub_cancel] at hm
  have hx : g+1 ≤ g*(g-D) := by nlinarith
  have hgeom : 0 ≤ geom g t :=
    sum_nonneg fun j _ => pow_nonneg (by linarith) _
  have hx' := mul_le_mul_of_nonneg_right hx (pow_nonneg (by linarith : 0 ≤ g) t)
  rw [cap_rec] at ha
  apply hm.trans
  apply le_trans _ ha
  unfold cap
  have hp : (g-1)*geom g t + 1 ≥ 0 := by nlinarith
  linarith only [hx', hp, pow_nonneg (by linarith : 0 ≤ g) t]


variable {D p y : ℝ}

/-- The slack at coefficient g controls every transfer loss. -/
theorem budget (hg : 15/8 ≤ g) (hd : D ≤ 1/8) (ha : cap g (g-D) r ≤ a) :
    (∑ i ∈ range r, c.P i) + (g*c.M r - c.U r) ≤ D*g^r*c.M 0 := by
  have ha' := mul_le_mul_of_nonneg_right ha c.start_pos.le
  have z := c.ledger (by linarith) (by linarith : 0 < g)
    (admissible hg hd ha (by linarith))
  unfold cap at ha' z
  linarith only [ha',z]

theorem mass_ratio (hg : 15/8 ≤ g) (hd : D ≤ 1/8) (ha : cap g (g-D) r ≤ a)
    (ht : c.U r ≤ g * c.M r) : c.M r ≤ (1+D)*g^r*c.M 0 := by
  have ha' := mul_le_mul_of_nonneg_right ha c.start_pos.le
  have z := c.ledger (by linarith) (by linarith : 0 < g+1)
    (admissible hg hd ha le_rfl)
  unfold cap at ha' z
  linarith only [ha',z, ht, c.residual_sum]

theorem first_small (hg : 15/8 ≤ g) (hd : D ≤ 1/8) (ha : cap g (g-D) r ≤ a)
    (ht : c.U r ≤ g * c.M r) (hr : 0 < r) :
    c.P 0 ≤ D*g^r*c.M 0 := by
  linarith only [ht,c.residual_first hr,c.budget hg hd ha]

/-- If the residual changes at any cut, the last residual includes the old bottom maximum. -/
def Crosses : Prop := ¬c.Regular → c.M 0 ≤ c.P 0 + c.P r

theorem deep_regular (hg : 15/8 ≤ g) (hd : D ≤ 1/8) (ha : cap g (g-D) r ≤ a)
    (ht : 2*c.U r ≤ 2*g*c.M r - c.P r) (hc : c.Crosses)
    (hs : 2*D*g^r < 1) : c.Regular := by
  by_contra hn
  have hr : 0 < r := by
    by_contra! h
    exact hn fun i hi => by omega
  have hm := mul_lt_mul_of_pos_right hs c.start_pos
  linarith only [ht,hm,c.budget hg hd ha,c.residual_first hr,hc hn,
    c.residual 0 (Nat.zero_le _)]

theorem shallow_regular (hg : 15/8 ≤ g) (hd : D ≤ 1/8) (ha : cap g (g-D) r ≤ a)
    (ht : c.U r ≤ g*c.M r) (hc : c.Crosses) (hp : c.P r ≤ D*g^r*c.M r)
    (hs : D*g^r*(1+(1+D)*g^r) < 1) : c.Regular := by
  by_contra hn
  have hr : 0 < r := by
    by_contra! h
    exact hn fun i hi => by omega
  have hpos : 0 ≤ D*g^r := by
    by_contra! h
    linarith only [mul_neg_of_neg_of_pos h c.last_pos,hp,c.residual r le_rfl]
  have hm := mul_le_mul_of_nonneg_left (c.mass_ratio hg hd ha ht) hpos
  linarith only [hm, hp, c.first_small hg hd ha ht hr, hc hn,
    mul_lt_mul_of_pos_right hs c.start_pos]

end Ledger

end Transition
