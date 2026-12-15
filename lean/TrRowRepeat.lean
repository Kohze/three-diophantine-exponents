import TrMain
import TrRowAffine

/-!
# Positive powers and the complete dilation set

Repeating a period keeps both attained extrema and multiplies the number of
cyclic top runs by the repetition count. Combined with the rigidity result,
this proves both inclusions for the possible dilations on the left arc.
-/

namespace Transition

open Finset

variable {n w m k ℓ r c d : ℕ} {a g L ρ : ℝ} {q : Row.Path n}

namespace Row.Path.Period

variable (p : q.Period w L)
include p

theorem repeat_power (hd : 0 < d) : q.Period (d*w) (L^d) := by
  refine ⟨Nat.mul_pos hd p.length, one_lt_pow₀ p.dilation hd.ne', ?_, ?_⟩
  · intro t
    clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, p.move, ih]
  · intro t i hi
    clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, p.scale _ _ hi, ih, pow_succ', mul_assoc]

theorem repeat_count (m d : ℕ) :
    q.excursions m 0 (d*w) = d*q.excursions m 0 w := by
  induction d with
  | zero => simp [excursions]
  | succ d ih =>
    have h : q.excursions m 0 (d*w+w) =
        q.excursions m 0 (d*w) + q.excursions m (d*w) w := by
      simp only [excursions, sum_range_add, Nat.zero_add]
    rw [Nat.succ_mul, h, ih, p.excursions_eq m (d*w), Nat.succ_mul]

end Row.Path.Period

theorem Realized.repeat_power (z : Realized ℓ r a g L c) (hd : 0 < d) :
    Realized ℓ r a g (L^d) (d*c) := by
  obtain ⟨ha, q, w, p, hb, hc, ⟨s, hs, hmin⟩, ⟨t, ht, hmax⟩⟩ := z
  have hw : w ≤ d*w := by
    simpa using Nat.mul_le_mul_right w (show 1 ≤ d from hd)
  exact ⟨ha, q, d*w, p.repeat_power hd, hb, by rw [p.repeat_count, hc],
    ⟨s, hs.trans_le hw, hmin⟩, ⟨t, ht.trans_le hw, hmax⟩⟩

theorem AffineRealized.repeat_power (z : AffineRealized ℓ r a g L c) (hd : 0 < d) :
    AffineRealized ℓ r a g (L^d) (d*c) :=
  realized_iff_affine.mp ((realized_iff_affine.mpr z).repeat_power hd)

theorem left_dilations (hl : 1 < ℓ) (ready : Ready r 2 ρ) :
    (∃ c, Realized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) L c) ↔
      ∃ j : ℕ, 0 < j ∧ L = ρ^j := by
  have idx : admissibleIndex ℓ r := ⟨by omega, Or.inr hl⟩
  obtain ⟨_, c, _, z, all⟩ := left_boundary idx ready
  constructor
  · rintro ⟨d, h⟩
    exact (all L d h).2.2 hl
  rintro ⟨j, hj, rfl⟩
  exact ⟨j*c, z.repeat_power hj⟩

theorem left_dilations_affine (hl : 1 < ℓ) (ready : Ready r 2 ρ) :
    (∃ c, AffineRealized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) L c) ↔
      ∃ j : ℕ, 0 < j ∧ L = ρ^j := by
  simpa only [realized_iff_affine] using left_dilations (L := L) hl ready

end Transition
