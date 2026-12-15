import TrPrefixData

/-!
# A uniform affine bound on every strict prefix

This proof treats the k = 2 endpoint with the same estimate as all higher k.
Instead of differentiating the fractional expression, we expand the local
inequality linearly in z = y - l and bound its coefficient by the prefix sizes.
-/

namespace Transition.Prefix.Cycle

variable {ι : Type*} {ℓ : ℕ} {ρ R l : ℝ} (C : Cycle ι ℓ R l)

theorem zBound (A : Params ℓ ρ R l) {j : ι} (hj : C.h j < ℓ) :
    0 ≤ C.y j - l ∧ C.y j - l ≤ R ∧ C.y j ≤ R ∧ C.p j ≤ 2 * R := by
  obtain ⟨hl, hp, hy⟩ := C.comp j hj
  have := A.lam
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem raw {j : ι} {i : ℕ} (hj : C.h j ≤ i) (hi : i < ℓ) :
    (1 - C.y j) * C.s (C.step j) i ≤ R - l := by
  have hp := (C.comp j (lt_of_le_of_lt hj hi)).2.1
  have hs := (C.bounds j (i+1) (by omega) hi).2
  have hm := mul_le_mul_of_nonneg_left hs (C.ppos j).le
  linarith only [hm, hp, C.shift j i hj hi]

variable (A : Params ℓ ρ R l)

include A

theorem smallPrefix {i : ℕ} (hi : 1 ≤ i) (hi' : i < ℓ) :
    ∀ j, C.s j i ≤ 3 * R / 2 := by
  apply C.upper hi hi'
  intro j hj
  have hy := (C.zBound A (lt_of_le_of_lt hj hi')).2.2.1
  have h₀ : 2 / 3 ≤ 1 - C.y j := by linarith only [hy, A.small]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (C.bounds (C.step j) i hi hi'.le).1
  linarith only [h₁, C.raw hj hi', A.lam]

theorem upper_mul {i : ℕ} (hi : 1 ≤ i) (hi' : i < ℓ) {B : ℝ}
    (reset : ∀ j, C.h j ≤ i → R * C.s (C.step j) i ≤ B) :
    ∀ j, R * C.s j i ≤ B := by
  have h : ∀ j, C.s j i ≤ B / R := by
    apply C.upper hi hi'
    intro j hj
    rw [le_div_iff₀ A.pos, mul_comm]
    exact reset j hj
  intro j
  rw [mul_comm]
  exact (le_div_iff₀ A.pos).mp (h j)

/-- An endpoint bound avoids a monotonicity assumption on the last prefix. -/
theorem endStep {i : ℕ} (hi : 1 ≤ i) (endpt : i + 1 = ℓ)
    {Z : ℝ} (hZ : ∀ j, C.h j < ℓ → C.y j - l ≤ Z) :
    ∀ j, R * C.s j i ≤ l * geom ρ i + 2 * l * ρ ^ (i-1) * Z := by
  have hi' : i < ℓ := by omega
  apply C.upper_mul A hi hi'
  intro j hj
  have hs := C.smallPrefix A hi hi' (C.step j)
  have last : C.s (C.step j) i ≤ 2 * l * ρ ^ i := by
    apply le_of_mul_le_mul_left _ A.rho_pos
    have hh := mul_le_mul_of_nonneg_left hs A.rho_pos.le
    have h₀ := A.last
    rw [← endpt, pow_succ] at h₀
    linarith only [hh, A.small, A.lam, A.rel, h₀]
  have hji := lt_of_le_of_lt hj hi'
  have hz := mul_le_mul (hZ j hji) last (C.bounds (C.step j) i hi hi'.le).1
    (le_trans (C.zBound A hji).1 (hZ j hji))
  have sum := A.sum
  rw [← endpt, geom_head] at sum
  apply le_of_mul_le_mul_left _ A.rho_pos
  have pow : ρ ^ i = ρ ^ (i-1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [pow] at hz
  have rel := congrArg (fun t => t * C.s (C.step j) i) A.rel
  linarith only [C.raw hj hi', hz, rel, sum]

/-- At every other prefix the perturbation has nonpositive sign. -/
theorem innerStep {i : ℕ} (hi : 1 ≤ i) (next : i+1 < ℓ)
    {Z : ℝ} (ih : ∀ j, R * C.s j (i+1) ≤ l * geom ρ (i+1) + 2 * l * ρ ^ i * Z) :
    ∀ j, R * C.s j i ≤ l * geom ρ i + 2 * l * ρ ^ (i-1) * Z := by
  have hi' : i < ℓ := by omega
  apply C.upper_mul A hi hi'
  intro j hj
  have hji := lt_of_le_of_lt hj hi'
  have h₀ := C.smallPrefix A hi hi' (C.step j)
  have h₁ := C.smallPrefix A (by omega : 1 ≤ i+1) next j
  have sum : C.s (C.step j) i + C.s j (i+1) ≤ 1 := by
    linarith only [h₀, h₁, A.small]
  have pert := mul_le_mul_of_nonneg_left sum (C.zBound A hji).1
  have cost := mul_le_mul_of_nonneg_right (C.comp j hji).2.1
    (C.bounds j (i+1) (by omega) next.le).1
  have shifted : (1 - l) * C.s (C.step j) i ≤ R * C.s j (i+1) - l := by
    linarith only [C.shift j i hj hi', cost, pert]
  rw [← A.rel] at shifted
  have step := ih j
  rw [geom_head, show ρ ^ i = ρ ^ (i-1) * ρ by
    rw [← pow_succ, Nat.sub_add_cancel hi]] at step
  apply le_of_mul_le_mul_left _ A.rho_pos
  linarith only [shifted, step]

theorem barrier {Z : ℝ} (hZ : ∀ j, C.h j < ℓ → C.y j - l ≤ Z)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i < ℓ) :
    ∀ j, R * C.s j i ≤ l * geom ρ i + 2 * l * ρ ^ (i-1) * Z := by
  have dim := A.dim
  have h : i ≤ ℓ-1 := by omega
  induction h using Nat.decreasingInduction with
  | self => exact C.endStep A hi (by omega) hZ
  | of_succ i hi₀ ih =>
    apply C.innerStep A hi (by omega)
    exact ih (by omega) (by omega)

theorem firstUpper {Z : ℝ} (hZ : ∀ j, C.h j < ℓ → C.y j - l ≤ Z) (j : ι) :
    R * C.s j 1 ≤ l + 2 * l * Z := by
  have dim := A.dim
  simpa [geom] using C.barrier A hZ (le_refl 1) (by omega) j

end Transition.Prefix.Cycle
