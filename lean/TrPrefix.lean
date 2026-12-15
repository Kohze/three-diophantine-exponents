import TrPrefixBarrier

/-!
# Rigidity of the first residual entry

The proof of Lemma 6 uses only normalized inequalities for a finite cycle.
It also yields the exact growth of the residual sum at each step.
-/

namespace Transition.Prefix

variable {ι : Type*} {ℓ : ℕ} {ρ R l : ℝ} (A : Params ℓ ρ R l) (C : Cycle ι ℓ R l)

namespace Cycle

include A

theorem atFirst {j : ι} (hj : C.h j = 1) : l ≤ R * C.s j 1 := by
  have dim := A.dim
  obtain ⟨hl, hp, _⟩ := C.comp j (by omega)
  have hz := mul_le_mul_of_nonneg_right (show l ≤ R by linarith only [A.twice, A.lam])
    (sub_nonneg.mpr hl)
  have h₀ := mul_le_mul_of_nonneg_left hp A.lam.le
  have h₁ := mul_le_mul_of_nonneg_left (C.low j hj) A.pos.le
  apply le_of_mul_le_mul_right _ (C.ppos j)
  linarith only [hz, h₀, h₁]

/-- Wait until the next first-rank move. The fraction cannot have increased. -/
theorem firstLower : ∀ j, l ≤ R * C.s j 1 := by
  obtain ⟨j, hj⟩ := C.first
  refine C.propagateBack (Q := fun b => l ≤ R * C.s b 1)
    (C.atFirst A hj) ?_
  intro b hb
  by_cases h : C.h b = 1
  · exact C.atFirst A h
  have dim := A.dim
  have hpos := C.hpos b
  have e := C.freeze b 1 le_rfl (by omega) (by omega)
  have t := mul_le_mul_of_nonneg_left (C.growth_ge b)
    (C.bounds (C.step b) 1 le_rfl (by omega)).1
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [t, e]) A.pos.le)

/-- No rank strictly between 1 and ℓ can be the least moving rank. -/
theorem deepFirst {j : ι} (hj : C.h j < ℓ) : C.h j = 1 := by
  by_contra hn
  have dim := A.dim
  have hpos := C.hpos j
  have hf := C.freeze j 1 le_rfl (by omega) (by omega)
  have hu := C.firstUpper A (Z := R) (fun b h => (C.zBound A h).2.1) j
  have hg : C.growth j ≤ 2 := by
    have h₀ := mul_le_mul_of_nonneg_right (C.firstLower A (C.step j))
      (show 0 ≤ C.growth j by linarith only [C.growth_ge j])
    rw [mul_assoc, hf] at h₀
    have h₁ := mul_le_mul_of_nonneg_left A.small A.lam.le
    apply le_of_mul_le_mul_left _ A.lam
    linarith only [h₀, hu, h₁, A.lam]
  obtain ⟨hy, hp⟩ := (C.zBound A hj).2.2
  have h₂ := mul_le_mul hg hp (C.ppos j).le (by norm_num)
  linarith only [A.small, h₂, hy, C.cash j hj]

/-- At the largest value of z the upper and lower bounds force z = 0. -/
theorem maxZero {j : ι} (hj : C.h j < ℓ)
    (hmax : ∀ b, C.h b < ℓ → C.y b - l ≤ C.y j - l) : C.y j - l = 0 := by
  have hz := (C.zBound A hj).1
  have hu := C.firstUpper A hmax j
  have low := mul_le_mul_of_nonneg_left (C.low j (C.deepFirst A hj)) A.pos.le
  have hi := mul_le_mul_of_nonneg_right hu (C.ppos j).le
  have cost := mul_le_mul_of_nonneg_left (C.comp j hj).2.1 A.lam.le
  have quarter : C.p j ≤ 1 / 4 := by linarith only [(C.zBound A hj).2.2.2, A.small]
  have err := mul_le_mul_of_nonneg_left quarter (mul_nonneg A.lam.le hz)
  have budget := mul_le_mul_of_nonneg_right A.twice hz
  have cut : l * (C.y j - l) ≤ 0 := by
    linarith only [low, hi, cost, err, budget]
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using cut) A.lam) hz

theorem fullFirst [Fintype ι] (j : ι) : R * C.s j 1 = l := by
  obtain ⟨b, hb, hm⟩ := C.max_z A.dim
  have hu := C.firstUpper A hm j
  rw [C.maxZero A hb hm] at hu
  exact le_antisymm (by simpa using hu) (C.firstLower A j)

end Cycle

include A

/-- Lemma 6 and the residual growth assertion immediately following it.
The third equality at h = 1 is x₁/M = λ = y, hence E = 0. -/
theorem rigidity [Fintype ι] : ∀ j,
    R * C.s j 1 = l ∧
    (C.h j < ℓ → C.h j = 1) ∧
    (C.h j = 1 → C.p j = R ∧ C.y j = l ∧ C.s j 1 * C.p j = l ∧ C.growth j = ρ) ∧
    (C.h j ≠ 1 → C.growth j = 1) := by
  intro j
  have dim := A.dim
  have first := C.fullFirst A j
  have sp : 0 < C.s j 1 := by
    apply lt_of_mul_lt_mul_left _ A.pos.le
    rw [mul_zero, first]
    exact A.lam
  refine ⟨first, fun h => C.deepFirst A h, ?_, ?_⟩
  · intro hj
    have hlt : C.h j < ℓ := by omega
    obtain ⟨b, hb, hm⟩ := C.max_z A.dim
    have y : C.y j = l := by
      have hy := hm j hlt
      rw [C.maxZero A hb hm] at hy
      linarith only [hy, (C.comp j hlt).1]
    have p : C.p j = R := by
      apply le_antisymm
      · linarith only [(C.comp j hlt).2.1, y]
      · apply le_of_mul_le_mul_left _ sp
        linarith only [first, y, C.low j hj]
    refine ⟨p, y, by rw [p, mul_comm, first], ?_⟩
    have cash := C.cash j hlt
    rw [y, p, ← A.rel] at cash
    exact mul_right_cancel₀ A.pos.ne' cash
  · intro hj
    have hpos := C.hpos j
    have frozen := C.freeze j 1 le_rfl (by omega) (by omega)
    have growth : l * C.growth j = l := by
      calc
        _ = (R * C.s (C.step j) 1) * C.growth j := by rw [C.fullFirst A]
        _ = l := by rw [mul_assoc, frozen, first]
    exact mul_left_cancel₀ A.lam.ne' (by simpa using growth : l * C.growth j = l * 1)


open Finset

/-- Count first-rank moves in a segment of consecutive blocks. -/
theorem dilation [Fintype ι] (j : ι) (N : ℕ) :
    (∏ i ∈ range N, C.growth (C.step^[i] j)) =
      ρ ^ (∑ i ∈ range N, if C.h (C.step^[i] j) = 1 then 1 else 0 : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, sum_range_succ, pow_add]
    by_cases h : C.h (C.step^[N] j) = 1
    · rw [ite_eq_left h, pow_one, ((rigidity A C _).2.2.1 h).2.2.2]
    · rw [ite_eq_right h, pow_zero, (rigidity A C _).2.2.2 h]

/-- Every dilation computed by telescoping the residual growth is an
integral power of ρ, with a strictly positive exponent for a proper period. -/
theorem power [Fintype ι] (j : ι) (N : ℕ) {L : ℝ} (hL : 1 < L)
    (prod : (∏ i ∈ range N, C.growth (C.step^[i] j)) = L) :
    ∃ d : ℕ, 0 < d ∧ L = ρ ^ d := by
  have he := prod.symm.trans (dilation A C j N)
  refine ⟨_, ?_, he⟩
  apply Nat.pos_of_ne_zero
  intro h
  rw [h, pow_zero] at he
  exact hL.ne he.symm

end Transition.Prefix
