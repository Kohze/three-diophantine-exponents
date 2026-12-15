import TrNatBlock

/-!
# Locating the third exponent in an exponential band

We follow the mass from a block moving the smallest coordinate up to a
vertex attaining the specified maximum. At every selected start, the
most recent block moving a residual coordinate supplies a scale for the
residual. Its distance is counted in blocks, including the marked block
itself. There is no need to identify the largest cyclic distance.
-/

namespace Transition.Natural

open Transition.Row Transition.Row.Path

noncomputable section

variable {ℓ r N s e t h i w : ℕ} {a g A G W L X P X' P' : ℝ}
variable {q : Row.Path (ℓ+1+(r+2))}

namespace BandProof

/-- At a selected start, record the past marked mass and the number of
block transitions from that mark. -/
def Lag (G X P : ℝ) : Prop :=
  ∃ (s : ℕ) (v : ℝ), 0 < s ∧ 0 < v ∧ v/2 ≤ P ∧ P ≤ 8*v ∧
    (G-8)^s * v ≤ X ∧ X ≤ (G+8)^s * v

theorem Lag.reset (hx : 0 < X) (hlo : (G-8)*X ≤ X') (hhi : X' ≤ (G+8)*X)
    (hpl : X/2 ≤ P') (hpu : P' ≤ 8*X) : Lag G X' P' :=
  ⟨1, X, Nat.one_pos, hx, hpl, hpu, by simpa only [pow_one] using hlo,
    by simpa only [pow_one] using hhi⟩

theorem Lag.step (z : Lag G X P) (hg : 64 ≤ G) (hlo : (G-8)*X ≤ X')
    (hhi : X' ≤ (G+8)*X) (he : P' = P) : Lag G X' P' := by
  obtain ⟨s,v,hs,hv,hpl,hpu,hl,hu⟩ := z
  rw [he]
  refine ⟨s+1, v, Nat.succ_pos _, hv, hpl, hpu, ?_, ?_⟩
  · rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by linarith)).trans hlo
  · rw [pow_succ', mul_assoc]
    exact hhi.trans (mul_le_mul_of_nonneg_left hu (by linarith))

theorem Lag.bound (z : Lag G X P) (near : Near r a g A G) (hw : 0 ≤ W)
    (hlo : A*G/8 * X ≤ W*P) (hhi : W*P ≤ 8*A*G * X) :
    ∃ s : ℕ, 0 < s ∧ low A G s ≤ W ∧ W ≤ high A G s := by
  obtain ⟨s,v,hs,hv,hpl,hpu,hl,hu⟩ := z
  have hg : 0 < G := by linarith only [near.large]
  have ha : 0 < A := by linarith only [near.height,hg]
  refine ⟨s,hs,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hv
    unfold low
    linarith only [hlo, mul_le_mul_of_nonneg_left hl (show 0 ≤ A*G/8 by positivity),
      mul_le_mul_of_nonneg_left hpu hw]
  · apply le_of_mul_le_mul_right _ hv
    unfold high
    linarith only [hhi, mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*A*G by positivity),
      mul_le_mul_of_nonneg_left hpl hw, mul_nonneg hw hv.le]

theorem peak_nonneg (hp : peak q ℓ r W) : 0 ≤ W := by
  have h₁ := q.M_pos 0 (show ℓ < ℓ+1+(r+2) by omega)
  have h₂ : 0 ≤ q.U 0 (ℓ+1) (r+2) := by
    unfold Path.U
    apply Finset.sum_nonneg
    intro i hi
    have := Finset.mem_range.mp hi
    exact (q.pos _ _ (by omega)).le
  have h₃ := (add_pos_of_pos_of_nonneg h₁ h₂).trans_le (hp.1 0)
  exact (pos_of_mul_pos_left h₃ (q.M_nonneg _ (by omega))).le

/-- Translate the attaining vertex arbitrarily far forward by scaling both
the total and the residual sums. -/
theorem late_peak (per : q.Period N L) (hp : peak q ℓ r W) (b : ℕ) :
    ∃ t, b ≤ t ∧ q.M t (ℓ+1) + q.U t (ℓ+1) (r+2) = W*q.M t ℓ := by
  induction b with
  | zero =>
    obtain ⟨t, ht⟩ := hp.2
    exact ⟨t, Nat.zero_le _, ht⟩
  | succ b ih =>
    obtain ⟨t, ht, he⟩ := ih
    have hn := per.length
    refine ⟨t+N, by omega, ?_⟩
    rw [per.M_scale _ (show ℓ+1 ≤ ℓ+1+(r+2) by omega), per.U_scale _ le_rfl,
      per.M_scale _ (show ℓ ≤ ℓ+1+(r+2) by omega), ← mul_add, he, mul_left_comm]

/-- The first marked block ends at a selected start. Both ends are late
enough to have a full predecessor chain. -/
theorem marked (per : q.Period N L) :
    ∃ s e t, 2*N*r ≤ s ∧ 2*N ≤ t ∧ q.Block ℓ s e t 0 ∧ q.Selected ℓ t := by
  obtain ⟨v,hv,_,hv'⟩ := per.moves (2*N*r+2*N) (i := 0) (by omega)
  obtain ⟨s,e,t,h,hsv,hvt,b,sel⟩ :=
    per.around (v := v) (ℓ := ℓ) (by omega) (by omega) (by omega)
  have ht := b.length per b.next.1
  have hh := b.minimum v hsv hvt
  have h0 : h = 0 := by omega
  subst h
  exact ⟨s,e,t,by omega,by omega,b,sel⟩

theorem propagate (near : Near r a g A G) (hl : 0 < ℓ) (per : q.Period N L)
    (band : q.Band (ℓ+1) (r+2) a g) (f : ℕ → ℕ)
    (start : 2*N*r ≤ f 0) (initial : Lag G (q.M (f 0+1) (ℓ+1)) (q.M (f 0+1) ℓ))
    (chain : ∀ j, j < w → ∃ e h, q.Block ℓ (f j) e (f (j+1)) h) (hi : i ≤ w) :
    2*N*r ≤ f i ∧ Lag G (q.M (f i+1) (ℓ+1)) (q.M (f i+1) ℓ) := by
  induction i with
  | zero => exact ⟨start, initial⟩
  | succ i ih =>
    obtain ⟨late, z⟩ := ih (by omega)
    obtain ⟨e,h,b⟩ := chain i hi
    obtain ⟨lo,up,limit,reset,fixed,_⟩ := block_bounds near hl per band b late
    refine ⟨late.trans b.start_lt.le, ?_⟩
    by_cases hh : h < ℓ
    · exact Lag.reset b.start.total_pos lo up (reset hh) limit
    exact z.step near.large lo up (fixed hh)

/-- In the block containing a maximizing vertex, the denominator at that
vertex dominates the initial residual. At the end of the selected top run
the residual is still exactly the initial one. -/
theorem at_peak (near : Near r a g A G) (hl : 0 < ℓ) (per : q.Period N L)
    (band : q.Band (ℓ+1) (r+2) a g) (hp : peak q ℓ r W)
    (b : q.Block ℓ s e t h) (late : 2*N*r ≤ s)
    (z : Lag G (q.M (s+1) (ℓ+1)) (q.M (s+1) ℓ))
    (hsi : s+1 ≤ i) (hit : i ≤ t+1)
    (he : q.M i (ℓ+1) + q.U i (ℓ+1) (r+2) = W*q.M i ℓ) :
    ∃ j : ℕ, 0 < j ∧ low A G j ≤ W ∧ W ≤ high A G j := by
  obtain ⟨_,_,_,_,_,same,lo,up⟩ := block_bounds near hl per band b late
  have hw := peak_nonneg hp
  apply z.bound near hw
  · have h := lo.trans (hp.1 _)
    rwa [same] at h
  · have h := up _ hsi hit
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left (q.M_mono hsi _) hw).trans h

theorem locate (near : Near r a g A G) (hl : 0 < ℓ) (per : q.Period N L)
    (band : q.Band (ℓ+1) (r+2) a g) (hp : peak q ℓ r W) :
    ∃ j : ℕ, 0 < j ∧ low A G j ≤ W ∧ W ≤ high A G j := by
  obtain ⟨s,e,t,late,ht,b,sel⟩ := marked per
  obtain ⟨lo,up,limit,reset,_⟩ := block_bounds near hl per band b late
  have z := Lag.reset b.start.total_pos lo up (reset hl) limit
  obtain ⟨v,hv,he⟩ := late_peak per hp (t+1)
  obtain ⟨u,_,_,hu,endBlock⟩ := per.deep hl (by omega) v
  obtain ⟨w,f,hf,hw,chain⟩ := per.segment (by omega) sel ht (by omega : t ≤ u)
    endBlock.start
  obtain ⟨i,_,hi,hiv,last⟩ := last_in (fun i => f i < v) (Nat.zero_le w) (by omega)
  have hi' : i < w := by
    by_contra! h
    have h' : i = w := by omega
    subst i
    omega
  have hv' := le_of_not_gt (last (i+1) (by omega) hi')
  have late₀ : 2*N*r ≤ f 0 := by rw [hf]; exact late.trans b.start_lt.le
  rw [← hf] at z
  obtain ⟨hlate,lag⟩ := propagate near hl per band f late₀ z chain hi
  obtain ⟨e',h',block⟩ := chain i hi'
  exact at_peak near hl per band hp block hlate lag hiv (Nat.le_succ_of_le hv') he

end BandProof

theorem bands_pos (hl : 0 < ℓ) (near : Near r a g A G) (z : realized ℓ r a g W) :
    ∃ s : ℕ, 0 < s ∧ low A G s ≤ W ∧ W ≤ high A G s := by
  obtain ⟨_,q,_,_,per,band,_,_,hp⟩ := z
  exact BandProof.locate near hl per band hp

theorem bands (hl : 0 < ℓ) (near : Near r a g A G) (z : realized ℓ r a g W) :
    ∃ s : ℕ, low A G s ≤ W ∧ W ≤ high A G s := by
  obtain ⟨s,_,h⟩ := bands_pos hl near z
  exact ⟨s,h⟩

end
end Transition.Natural
