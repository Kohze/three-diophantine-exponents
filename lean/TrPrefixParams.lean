import TrPrefixData

/-!
# Parameters of the geometric bottom list

For θ = 1/ρ the manuscript divides powers of θ by their sum. Multiplying
through by ρ^ℓ gives the equivalent formulas in positive powers of ρ.
-/

namespace Transition.Prefix

variable {ℓ : ℕ} {ρ R l : ℝ}

private theorem tail (g : ℝ) (i : ℕ) :
    geom g (i+1) = geom g i + g ^ i := Finset.sum_range_succ _ _

theorem geom_one_le (hℓ : 0 < ℓ) (hρ : 0 < ρ) : 1 ≤ geom ρ ℓ := by
  induction ℓ with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simp [geom]
    | succ i =>
      rw [tail]
      exact (ih (Nat.succ_pos _)).trans (le_add_of_nonneg_right (pow_nonneg hρ.le _))

theorem geom_bounds (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hr : R = geom ρ ℓ / geom ρ (ℓ+1)) (hl : l = 1 / geom ρ (ℓ+1)) :
    0 < R ∧ R < 1 / ρ ∧ 0 < l ∧ l ≤ R ∧ ρ * R = 1 - l ∧
    l * geom ρ ℓ = R ∧ (1 < ℓ → l < R) := by
  have small := geom_one_le hℓ hρ
  have big := geom_one_le (Nat.succ_pos ℓ) hρ
  have bp : 0 < geom ρ (ℓ+1) := zero_lt_one.trans_le big
  have rp : 0 < R := hr.symm ▸ div_pos (zero_lt_one.trans_le small) bp
  have lp : 0 < l := hl.symm ▸ div_pos zero_lt_one bp
  have rel : ρ * R = 1 - l := by
    rw [hr, hl, ← mul_div_assoc]
    apply (div_eq_iff bp.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ bp.ne', geom_head]
    ring
  have sum : l * geom ρ ℓ = R := by
    rw [hr, hl, div_mul_eq_mul_div, one_mul]
  refine ⟨rp, (lt_div_iff₀ hρ).mpr (by linarith only [rel, lp]), lp, ?_, rel, sum, ?_⟩
  · rw [hr, hl]
    exact div_le_div_of_nonneg_right small bp.le
  · intro dim
    obtain ⟨i, hi⟩ : ∃ i, ℓ = i+1 := ⟨ℓ-1, by omega⟩
    have large : 1 < geom ρ ℓ := by
      rw [hi, tail]
      exact (geom_one_le (by omega : 0 < i) hρ).trans_lt
        (lt_add_of_pos_right _ (pow_pos hρ _))
    rw [hr, hl]
    exact div_lt_div_of_pos_right large bp

theorem geom_reverse (hρ : 0 < ρ) (i : ℕ) :
    geom ρ⁻¹ (i+1) * ρ ^ i = geom ρ (i+1) := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [tail ρ⁻¹ (i+1), add_mul, inv_pow, inv_mul_cancel₀ (pow_pos hρ _).ne',
      pow_succ, ← mul_assoc, ih, geom_head ρ (i+1)]
    ring

theorem roots (hρ : 0 < ρ) (ℓ : ℕ) :
    1 - 1 / geom ρ⁻¹ (ℓ+1) = geom ρ ℓ / geom ρ (ℓ+1) ∧
    (ρ⁻¹)^ℓ / geom ρ⁻¹ (ℓ+1) = 1 / geom ρ (ℓ+1) := by
  have bp : 0 < geom ρ (ℓ+1) := zero_lt_one.trans_le (geom_one_le (Nat.succ_pos ℓ) hρ)
  have pn := (pow_pos hρ ℓ).ne'
  constructor
  · rw [← mul_div_mul_right 1 _ pn, one_mul, geom_reverse hρ]
    apply (eq_div_iff bp.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ bp.ne', tail]
    ring
  · rw [← mul_div_mul_right ((ρ⁻¹)^ℓ) _ pn, inv_pow, inv_mul_cancel₀ pn, geom_reverse hρ]

theorem Params.of_geom (hℓ : 2 ≤ ℓ) (hρ : 8 ≤ ρ)
    (hr : R = geom ρ ℓ / geom ρ (ℓ+1)) (hl : l = 1 / geom ρ (ℓ+1)) :
    Params ℓ ρ R l := by
  obtain ⟨rp, _, lp, _, rel, sum, _⟩ :=
    geom_bounds (by omega) (by linarith) hr hl
  have small := mul_le_mul_of_nonneg_right hρ rp.le
  exact ⟨hℓ, by linarith, rp, by linarith, lp, rel, sum⟩

theorem Params.of_root (hℓ : 2 ≤ ℓ) (hρ : 8 ≤ ρ)
    (hr : R = 1 - 1 / geom ρ⁻¹ (ℓ+1)) (hl : l = (ρ⁻¹)^ℓ / geom ρ⁻¹ (ℓ+1)) :
    Params ℓ ρ R l := by
  obtain ⟨r, l'⟩ := roots (by linarith : 0 < ρ) ℓ
  exact Params.of_geom hℓ hρ (hr.trans r) (hl.trans l')

end Transition.Prefix
