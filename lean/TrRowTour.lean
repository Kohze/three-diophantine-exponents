import TrRowPeriod
import TrPrefixPath

/-!
# A full finite cycle of selected starts

The cycle consists of all selected starts in a segment of one full period.
The seam uses the actual dilation of the path. In particular the product of
residual ratios need not be imposed as an extra assumption.
-/

namespace Transition.Row.Path

open Finset

variable {n N ℓ s e t h w : ℕ} {L : ℝ} {q : Path n}

/-- No selected start can be skipped inside a block. -/
theorem Block.no_skip (b : q.Block ℓ s e t h) {v : ℕ} (hv : q.Selected ℓ v)
    (hvt : v < t) : v ≤ s := by
  by_contra! hvs
  have hev : e ≤ v := le_of_not_gt fun hve =>
    (not_lt_of_ge (b.top _ hvs hve)) hv.1.1
  obtain ⟨u, hvu, hu, top⟩ := hv.2
  have hut : u < t := lt_of_not_ge fun htu =>
    (not_lt_of_ge (top _ hvt htu)) b.next.1
  exact (not_lt_of_ge hu) (b.gap _ (by omega) hut.le)

theorem Period.segment (per : q.Period N L) (hd : ℓ+2 < n)
    (hs : q.Selected ℓ s) (hN : 2*N ≤ s) (hst : s ≤ t) (ht : q.Start (ℓ+1) t) :
    ∃ (w : ℕ) (f : ℕ → ℕ), f 0 = s ∧ f w = t ∧
      ∀ i, i < w → ∃ e h, q.Block ℓ (f i) e (f (i+1)) h := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : s = t
    · exact ⟨0, fun _ => s, rfl, h, fun i hi => by omega⟩
    obtain ⟨u, e, _, hl⟩ := per.prev (m := ℓ+1) (d := 1) (by omega) hd ht (hN.trans hst)
    obtain ⟨h, hb⟩ := hl.block ht
    obtain ⟨w, f, hf, hw, chain⟩ := ih u hb.start_lt (hb.no_skip hs (by omega)) hl.start
    refine ⟨w+1, fun i => if i ≤ w then f i else t, by simpa using hf, by simp, ?_⟩
    intro i hi
    by_cases hii : i < w
    · simpa only [ite_eq_left hii.le, ite_eq_left (show i+1 ≤ w by omega)] using chain i hii
    have he : i = w := by omega
    subst i
    exact ⟨e, h, by simpa [hw] using hb⟩

private def advance (hw : 0 < w) (i : Fin w) : Fin w :=
  if h : i.val+1 < w then ⟨i.val+1, h⟩ else ⟨0, hw⟩

private theorem advance_eq (hw : 0 < w) {i : ℕ} (hi : i < w) :
    (advance hw)^[i] ⟨0, hw⟩ = ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [advance, hi]

private theorem advance_all (hw : 0 < w) (i j : Fin w) :
    ∃ d : ℕ, (advance hw)^[d] i = j := by
  have zero : (advance hw)^[w] ⟨0, hw⟩ = ⟨0, hw⟩ := by
    obtain ⟨u, rfl⟩ : ∃ u, w = u+1 := ⟨w-1, by omega⟩
    rw [Function.iterate_succ_apply', advance_eq hw (show u < u+1 by omega)]
    simp [advance]
  have h : (advance hw)^[w-i.val] i = ⟨0, hw⟩ := by
    have h' := congrArg (fun x => (advance hw)^[w-i.val] x) (advance_eq hw i.isLt)
    rw [← h', ← Function.iterate_add_apply, Nat.sub_add_cancel i.isLt.le]
    exact zero
  exact ⟨j.val+(w-i.val), by rw [Function.iterate_add_apply, h, advance_eq hw j.isLt]⟩

private theorem telescope (F : ℕ → ℝ) (hp : ∀ i, 0 < F i) (w : ℕ) :
    (∏ i ∈ range w, F (i+1) / F i) = F w / F 0 := by
  induction w with
  | zero => simp [(hp 0).ne']
  | succ w ih =>
    rw [prod_range_succ, ih, mul_comm, div_mul_div_cancel₀ (hp w).ne']

theorem Period.tour (per : q.Period N L) (hl : 0 < ℓ) (hd : ℓ+2 < n) (b : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (B : Tour q ℓ ι), (∀ j, b ≤ B.s j) ∧
      ∃ (j : ι) (w : ℕ), L = ∏ i ∈ range w,
        q.M (B.t (B.step^[i] j)+1) ℓ / q.M (B.s (B.step^[i] j)+1) ℓ := by
  obtain ⟨s,e,t,hb,hb₀⟩ := per.deep hl hd (b+2*N)
  have hn := per.length
  obtain ⟨w, f, hf, he, chain⟩ := per.segment hd hb₀.selected (by omega)
    (show s ≤ s+N by omega) (hb₀.start.translate per)
  have hw : 0 < w := by
    by_contra! h
    have hw' : w = 0 := by omega
    subst w
    omega
  have late : ∀ i, i ≤ w → b ≤ f i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨_, _, hi'⟩ := chain i hi
      exact (ih (by omega)).trans hi'.start_lt.le
  have all_blocks : ∀ i : Fin w, ∃ e h, q.Block ℓ (f i.val) e (f (i.val+1)) h :=
    fun i => chain i i.isLt
  choose E H blk using all_blocks
  have first : ∃ i, H i = 0 := by
    obtain ⟨v, h₁, h₂, hv⟩ := per.moves (s+1) (i := 0) (by omega)
    obtain ⟨i, _, hi, hiv, last⟩ :=
      last_in (fun i => f i < v) (Nat.zero_le w) (by omega)
    have hi' : i < w := by
      by_contra! h
      have h' : i = w := by omega
      subst i
      omega
    have hvi := le_of_not_gt (last (i+1) (by omega) hi')
    exact ⟨⟨i, hi'⟩, Nat.eq_zero_of_le_zero ((blk ⟨i, hi'⟩).minimum v hiv hvi |>.trans hv.le)⟩
  have same : ∀ i : Fin w, ∃ c : ℝ, 0 < c ∧
      ∀ j, j ≤ ℓ+1 → q.M (f (i.val+1)+1) j = c * q.M (f (advance hw i).val+1) j := by
    intro i
    by_cases hi : i.val+1 < w
    · exact ⟨1, one_pos, fun j _ => by simp [advance, hi]⟩
    have hi' : i.val+1 = w := by omega
    refine ⟨L, lt_trans zero_lt_one per.dilation, ?_⟩
    intro j hj
    simp only [advance, dite_eq_right hi]
    rw [hi', he, hf, show s+N+1 = s+1+N by omega, per.M_scale (s+1) (show j ≤ n by omega)]
  let B : Tour q ℓ (Fin w) := ⟨advance hw, advance_all hw,
    fun i => f i.val, E, fun i => f (i.val+1), H, blk, first, same⟩
  refine ⟨Fin w, inferInstance, B, fun i => late _ i.isLt.le, ⟨0,hw⟩, w, ?_⟩
  let F : ℕ → ℝ := fun i => q.M (f i+1) ℓ
  have hp : ∀ i, 0 < F i := by
    intro i
    obtain ⟨l, rfl⟩ : ∃ l, ℓ = l+1 := ⟨ℓ-1, by omega⟩
    exact q.M_pos _ (by omega)
  have hw' : F w = L*F 0 := by
    unfold F
    rw [hf, he, show s+N+1 = s+1+N by omega, per.M_scale _ (show ℓ ≤ n by omega)]
  calc
    L = F w / F 0 := by rw [hw', mul_div_cancel_right₀ _ (hp 0).ne']
    _ = ∏ i ∈ range w, F (i+1) / F i := (telescope F hp w).symm
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      have hx : B.step^[i] ⟨0, hw⟩ = ⟨i, mem_range.mp hi⟩ := advance_eq hw _
      rw [hx]

end Transition.Row.Path
