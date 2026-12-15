import TrRowBlock
import TrPrefix

/-!
# From a tour of legal blocks to normalized prefix data

Tour indices identify blocks modulo scaling. The matching condition on bottom
sums allows each block to be represented at its own scale.
-/

namespace Transition.Row.Path

open Transition.Prefix

noncomputable section

structure Tour {n : ℕ} (q : Path n) (ℓ : ℕ) (ι : Type*) where
  step : ι → ι
  reaches : ∀ j k, ∃ d : ℕ, step^[d] j = k
  s : ι → ℕ
  e : ι → ℕ
  t : ι → ℕ
  h : ι → ℕ
  block : ∀ j, q.Block ℓ (s j) (e j) (t j) (h j)
  first : ∃ j, h j = 0
  same : ∀ j, ∃ d : ℝ, 0 < d ∧
    ∀ i, i ≤ ℓ + 1 → q.M (t j + 1) i = d * q.M (s (step j) + 1) i

namespace Tour

variable {n ℓ : ℕ} {ι : Type*} {q : Path n} {R l : ℝ} (B : Tour q ℓ ι)

theorem normalized (j : ι) {i : ℕ} (hi : i ≤ ℓ+1) :
    q.M (B.s (B.step j)+1) i / q.M (B.s (B.step j)+1) ℓ =
      q.M (B.t j+1) i / q.M (B.t j+1) ℓ := by
  obtain ⟨d, hd, he⟩ := B.same j
  rw [he i hi, he ℓ (by omega), mul_div_mul_left _ _ hd.ne']

private theorem prefix_mono (t : ℕ) {i m : ℕ} (hi : i ≤ m) (hm : m ≤ n) :
    q.M t i ≤ q.M t m := by
  induction m, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [q.M_succ]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (q.pos _ _ hm).le)

private theorem res_pos (t : ℕ) (hℓ : 0 < ℓ) (hd : ℓ+1 < n) :
    0 < q.M t ℓ := by
  obtain ⟨i, rfl⟩ : ∃ i, ℓ = i+1 := ⟨ℓ-1, by omega⟩
  exact q.M_pos t (by omega)

def cycle (hℓ : 0 < ℓ) (hd : ℓ+1 < n)
    (comp : ∀ j, B.h j + 1 < ℓ →
      l ≤ q.y ℓ (B.s j) (B.t j) (B.h j) ∧
      q.p ℓ (B.s j) ≤ R + (q.y ℓ (B.s j) (B.t j) (B.h j) - l) ∧
      2 * q.y ℓ (B.s j) (B.t j) (B.h j) ≤ q.p ℓ (B.s j)) :
    Cycle ι ℓ R l where
  step := B.step
  reaches := B.reaches
  h j := B.h j + 1
  p j := q.p ℓ (B.s j)
  y j := q.y ℓ (B.s j) (B.t j) (B.h j)
  growth j := q.M (B.t j+1) ℓ / q.M (B.s j+1) ℓ
  s j i := q.M (B.s j+1) i / q.M (B.s j+1) ℓ
  hpos _ := Nat.succ_pos _
  first := by
    obtain ⟨j, hj⟩ := B.first
    exact ⟨j, by simp only [hj]⟩
  ppos j := div_pos (res_pos _ hℓ hd) (B.block j).start.total_pos
  growth_ge j := (one_le_div (res_pos _ hℓ hd)).mpr
    (q.M_mono (Nat.succ_le_succ (B.block j).start_lt.le) _)
  bounds j i _ hi := by
    have rr := res_pos (q := q) (B.s j+1) hℓ hd
    exact ⟨div_nonneg (q.M_nonneg _ (by omega)) rr.le,
      (div_le_one rr).mpr (prefix_mono _ hi (by omega))⟩
  freeze j i _ hi hi' := by
    rw [B.normalized j (by omega),
      div_mul_div_cancel₀ (res_pos (q := q) (B.t j+1) hℓ hd).ne',
      (B.block j).fixed_prefix (by omega)]
  cash j _ := by
    unfold p
    rw [div_mul_div_cancel₀ (res_pos (q := q) (B.s j+1) hℓ hd).ne',
      (B.block j).start.shift_total (B.t j) (B.h j),
      mul_div_cancel_right₀ _ (B.block j).start.total_pos.ne']
  low j hj := by
    unfold p
    rw [div_mul_div_cancel₀ (res_pos (q := q) (B.s j+1) hℓ hd).ne']
    apply (le_div_iff₀ (B.block j).start.total_pos).mpr
    rw [(B.block j).start.y_mul, M, U_one, show B.h j = 0 by omega]
    have hn := (B.block j).excess_nonneg
    rw [show B.h j = 0 by omega] at hn
    exact sub_le_self _ hn
  shift j i hi hi' := by
    rw [B.normalized j (by omega)]
    apply le_of_mul_le_mul_right _ (B.block j).start.total_pos
    rw [sub_mul (_ * _), mul_right_comm (q.p _ _), (B.block j).start.p_mul,
      mul_div_cancel₀ _ (res_pos (q := q) (B.s j+1) hℓ hd).ne',
      mul_right_comm (1 - _), ← (B.block j).start.shift_total,
      mul_div_cancel₀ _ (res_pos (q := q) (B.t j+1) hℓ hd).ne']
    exact (B.block j).shift (by omega) hi'.le
  comp := comp

end Tour

end
end Transition.Row.Path
