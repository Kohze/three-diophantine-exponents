import TrWindowExist
import TrPrefixParams
import TrInterlaceData

/-! Initial and terminal rows of every excursion. Index zero is the
distinguished start, and index N is its scaled copy. -/

namespace Transition.Window

noncomputable section

/-- Sufficient endpoint data for interpolation. All indices are zero-based. -/
structure Rows (N r e : ℕ) (g a ρ : ℝ) (M : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) : Prop where
  length : 0 < N
  a_pos : 0 < a
  g_one : 1 < g
  dilation : 1 < ρ
  init : M 0 = 1
  final : M N = ρ
  m_pos : ∀ i, i ≤ N → 0 < M i
  m_inc : ∀ i, i < N → M i < M (i+1)
  m_cap : ∀ i, i < N → M (i+1) ≤ g * M i
  m_hit : M 1 = g * M 0
  b_pos : ∀ i, i ≤ N → ∀ j, j < e+1 → 0 < B i j
  t_pos : ∀ i, i ≤ N → ∀ j, j < r+2 → 0 < T i j
  b_sum : ∀ i, i ≤ N → (∑ j ∈ Finset.range (e+1), B i j) = M i
  t_sum : ∀ i, i ≤ N → (∑ j ∈ Finset.range (r+2), T i j) = a * M i
  top : ∀ i, i < N → Step (r+2) (T i) (T (i+1))
  bottom : ∀ i, i < N → Replacement (e+1) (B i) (B (i+1))
  tie : ∀ i, i ≤ N → B i e = T i 0
  b_scale : ∀ j, j < e+1 → B N j = ρ * B 0 j
  t_scale : ∀ j, j < r+2 → T N j = ρ * T 0 j

variable {N r e i j : ℕ} {ρ R l g s G a : ℝ} {M d c : ℕ → ℝ}

def maxD (N : ℕ) (ρ R l : ℝ) (M : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1-R else D N ρ l M i

def tailC (r : ℕ) (a : ℝ) (M d : ℕ → ℝ) (i : ℕ) : ℝ :=
  a * M i - ∑ j ∈ Finset.range (r+1), d (i+j)

def topRow (r : ℕ) (d c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j < r+1 then d (i+j) else c i

def bottomRow (e : ℕ) (ρ l : ℝ) (d : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j < e then ρ^j * l * (if i = 0 then 1 else ρ) else d i

theorem Parameters.value_pos (p : Parameters r g R l ρ s) : 0 < value g R l r := by
  have hg := p.g_pos
  have hR := p.hR
  have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := r) p.g_one.le)
    (show 0 ≤ ((r : ℝ)+2)*R by positivity)
  have h2 : 0 < g - loss r R l := by
    unfold loss
    linarith only [p.small,h1,p.g_one,hR,p.hl]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => pow_nonneg hg.le _)
    (mul_pos h2 (pow_pos hg _))

theorem Path.positive (b : Path N r g s ρ M) (hs : 1 ≤ s) (hi : i ≤ N) : 0 < M i :=
  zero_lt_one.trans_le (b.monotone hs (le_refl i) hi).1

theorem Path.strict (b : Path N r g s ρ M) (hs : 1 < s) (hi : i < N) : M i < M (i+1) :=
  (lt_mul_of_one_lt_left (b.positive hs.le hi.le) hs).trans_le (b.lower i hi)

theorem maxD_zero (N : ℕ) (ρ R l : ℝ) (M : ℕ → ℝ) : maxD N ρ R l M 0 = 1-R := by
  simp [maxD]

theorem maxD_in (hi : 0 < i) (hi' : i ≤ N) :
    maxD N ρ R l M i = M i - (1-l) := by
  simp [maxD, D, hi.ne', hi']

theorem maxD_scale (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hj : j ≤ r+1) : maxD N ρ R l M (N+j) = ρ * maxD N ρ R l M j := by
  have hN := b.length
  by_cases h : j = 0
  · subst j
    rw [Nat.add_zero, maxD_zero, maxD_in (by omega) le_rfl, b.final, ← p.balance]
    ring
  have hx : M (0+j) = g^j * M 0 := by
    apply stretch
    intro x hx
    exact b.first (0+x) (by omega)
  rw [zero_add, b.init, mul_one] at hx
  rw [maxD_in (by omega : 0 < j) (by omega), hx]
  rw [maxD,D,ite_eq_right (by omega : N+j ≠ 0),ite_eq_right (by omega : ¬ N+j ≤ N),
      b.exact_pad le_rfl (by omega) (by omega),b.final]
  ring

theorem maxD_mono (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : i ≤ j) (hj : j ≤ N+r+1) :
    maxD N ρ R l M i ≤ maxD N ρ R l M j := by
  have hN := b.length
  have hsmall : ∀ x y, x ≤ y → y ≤ N → maxD N ρ R l M x ≤ maxD N ρ R l M y := by
    intro x y hxy hy
    by_cases hz : x = 0
    · subst x
      by_cases hy0 : y = 0
      · exact hy0 ▸ le_rfl
      have hm := (b.monotone p.hs.le (show 1 ≤ y by omega) hy).2
      rw [b.M_one] at hm
      rw [maxD_zero, maxD_in (by omega) hy]
      linarith only [hm,p.hδ]
    rw [maxD_in (by omega : 0 < x) (by omega),maxD_in (by omega : 0 < y) hy]
    exact sub_le_sub (b.monotone p.hs.le hxy hy).2 le_rfl
  by_cases h : j ≤ N
  · exact hsmall i j hi h
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
  have hlarge : ∀ x, N ≤ x → x ≤ j → maxD N ρ R l M x ≤ maxD N ρ R l M j := by
    intro x hx hx'
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hx
    rw [hq,ht,maxD_scale p b (show q ≤ r+1 by omega),maxD_scale p b (show t ≤ r+1 by omega)]
    exact mul_le_mul_of_nonneg_left (hsmall t q (by omega) (by omega)) p.rho_pos.le
  by_cases h' : N ≤ i
  · exact hlarge i h' hi
  exact le_trans (hsmall i N (by omega) le_rfl) (hlarge N le_rfl (by omega))

theorem maxD_pos (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hj : j ≤ N+r+1) : 0 < maxD N ρ R l M j := by
  apply lt_of_lt_of_le _ (maxD_mono p b (Nat.zero_le j) hj)
  rw [maxD_zero]
  linarith only [p.balance,p.hl,lt_mul_of_one_lt_left p.hR p.hρ]


theorem tailC_scale (p : Parameters r g R l ρ s) (b : Path N r g s ρ M) :
    tailC r a M (maxD N ρ R l M) N = ρ * tailC r a M (maxD N ρ R l M) 0 := by
  let d := maxD N ρ R l M
  have he : (∑ j ∈ Finset.range (r+1), d (N+j)) =
      (∑ j ∈ Finset.range (r+1), d (0+j) * ρ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [zero_add, mul_comm]
    exact maxD_scale p b (Finset.mem_range.mp hx).le
  rw [sum_scale] at he
  change a * M N - (∑ j ∈ Finset.range (r+1), d (N+j)) =
    ρ * (a * M 0 - ∑ j ∈ Finset.range (r+1), d (0+j))
  rw [he,b.init,b.final]
  ring

theorem tailC_bounds (p : Parameters r g R l ρ s) (b : Path N r g s ρ M) (hi : i ≤ N) :
    let d := maxD N ρ R l M
    let c := tailC r (value g R l r) M d
    d (i+r) ≤ c i ∧ c i ≤ d (i+r+1) := by
  let d := maxD N ρ R l M
  let c := tailC r (value g R l r) M d
  have h : ∀ x, 1 ≤ x → x ≤ N → d (x+r) ≤ c x ∧ c x ≤ d (x+r+1) := by
    intro x hx hx'
    obtain ⟨C,h1,h2,h3⟩ := fits_iff.mp (all_windows p b hx hx').1
    have he : ∀ j, d (x+j) = D N ρ l M (x+j) := by
      intro j
      exact ite_eq_right (by omega : x+j ≠ 0)
    have hc : c x = C := by
      unfold c tailC
      simp only [he]
      linarith only [h3]
    rw [hc,he,Nat.add_assoc,he,← Nat.add_assoc]
    exact ⟨h1,h2⟩
  change d (i+r) ≤ c i ∧ c i ≤ d (i+r+1)
  by_cases hx : i = 0
  · subst i
    have hN := b.length
    obtain ⟨h1,h2⟩ := h N (by omega) le_rfl
    have he : c N = ρ * c 0 := tailC_scale p b
    have hd : ∀ j, j ≤ r+1 → d (N+j) = ρ * d j := fun _ hj => maxD_scale p b hj
    rw [he,hd r (by omega)] at h1
    rw [he,Nat.add_assoc,hd (r+1) le_rfl] at h2
    rw [zero_add]
    exact ⟨le_of_mul_le_mul_left h1 p.rho_pos,le_of_mul_le_mul_left h2 p.rho_pos⟩
  exact h i (by omega) hi

theorem top_sum (r : ℕ) (a : ℝ) (M d : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range (r+2), topRow r d (tailC r a M d) i j) = a * M i := by
  rw [Finset.sum_range_succ]
  have he : (∑ j ∈ Finset.range (r+1), topRow r d (tailC r a M d) i j) =
      ∑ j ∈ Finset.range (r+1), d (i+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ite_eq_left (Finset.mem_range.mp hj)
  rw [he,topRow,ite_eq_right (lt_irrefl _),tailC]
  ring

theorem top_sorted (hd : ∀ x y, x ≤ y → y ≤ N+r+1 → d x ≤ d y)
    (hc : ∀ i, i ≤ N → d (i+r) ≤ c i ∧ c i ≤ d (i+r+1)) (hi : i ≤ N) :
    Sorted (r+2) (topRow r d c i) := by
  intro x y hxy hy
  unfold topRow
  by_cases hx' : x < r+1
  · rw [ite_eq_left hx']
    split
    · exact hd _ _ (by omega) (by omega)
    · exact (hd _ _ (by omega) (show i+r ≤ N+r+1 by omega)).trans (hc i hi).1
  · rw [ite_eq_right hx',ite_eq_right (by omega : ¬ y < r+1)]

theorem top_step (hd : ∀ x y, x ≤ y → y ≤ N+r+1 → d x ≤ d y)
    (hc : ∀ i, i ≤ N → d (i+r) ≤ c i ∧ c i ≤ d (i+r+1)) (hi : i < N) :
    Step (r+2) (topRow r d c i) (topRow r d c (i+1)) := by
  refine ⟨top_sorted hd hc hi.le,top_sorted hd hc hi,?_,?_⟩
  · intro j hj
    rw [topRow,topRow,ite_eq_left (by omega : j < r+1)]
    split
    · rw [show i+(j+1) = i+1+j by omega]
    · rw [show i+1+j = i+r+1 by omega]
      exact (hc i hi.le).2
  · rw [topRow,topRow,ite_eq_right (by omega : ¬ r+2-1 < r+1),
        ite_eq_right (by omega : ¬ r+2-1 < r+1)]
    have h := (hc (i+1) hi).1
    rw [show i+1+r = i+r+1 by omega] at h
    exact (hc i hi.le).2.trans h

theorem bottom_last (hbal : ρ * R = 1-l) (hsum : l * geom ρ e = R) :
    ρ^e * l = 1-R := by
  have h := congrArg (fun x : ℝ => x * l) (geom_sub ρ e)
  have h' := congrArg (fun x : ℝ => x * ρ) hsum
  linarith only [h,h',hsum,hbal]

theorem bottom_sum (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hsum : l * geom ρ e = R) (hi : i ≤ N) :
    (∑ j ∈ Finset.range (e+1), bottomRow e ρ l (maxD N ρ R l M) i j) = M i := by
  rw [Finset.sum_range_succ]
  have he : (∑ j ∈ Finset.range e, bottomRow e ρ l (maxD N ρ R l M) i j) =
      ∑ j ∈ Finset.range e, ρ^j * l * (if i=0 then 1 else ρ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ite_eq_left (Finset.mem_range.mp hj)
  rw [he,sum_scale,geom_mul,mul_comm (geom ρ e),hsum,bottomRow,ite_eq_right (lt_irrefl e)]
  by_cases hz : i = 0
  · subst i
    simp [b.init,maxD_zero]
  · rw [ite_eq_right hz,maxD_in (by omega) hi,mul_comm R,p.balance]
    ring



theorem bottom_sorted (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hsum : l * geom ρ e = R) (hi : i ≤ N) :
    Sorted (e+1) (bottomRow e ρ l (maxD N ρ R l M) i) := by
  intro x y hxy hy
  have hp := p.rho_pos
  have hl := p.hl
  have hfac : 0 ≤ (if i=0 then (1:ℝ) else ρ) := by split <;> positivity
  unfold bottomRow
  by_cases hx : x < e
  · rw [ite_eq_left hx]
    by_cases hy' : y < e
    · rw [ite_eq_left hy']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.hρ.le hxy) hl.le) hfac
    · rw [ite_eq_right hy']
      apply le_trans _ (maxD_mono p b (Nat.zero_le i) (by omega))
      rw [maxD_zero, ← bottom_last p.balance hsum]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.hρ.le hx) hl.le
      rw [pow_succ] at h
      have hf : (if i=0 then (1:ℝ) else ρ) ≤ ρ := by
        split
        · exact p.hρ.le
        · exact le_rfl
      exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) (by linarith only [h])
  rw [ite_eq_right hx,ite_eq_right (by omega : ¬ y < e)]

theorem bottom_step (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hsum : l * geom ρ e = R) (hi : i < N) :
    Replacement (e+1) (bottomRow e ρ l (maxD N ρ R l M) i)
      (bottomRow e ρ l (maxD N ρ R l M) (i+1)) := by
  refine ⟨bottom_sorted p b hsum hi.le, bottom_sorted p b hsum hi, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel,bottomRow,lt_self_iff_false,ite_false]
    exact maxD_mono p b (by omega) (by omega)
  by_cases hz : i = 0
  · subst i
    refine ⟨0,by omega,by omega,?_⟩
    intro x _ hx
    rw [bottomRow,bottomRow,ite_eq_left (by omega : x < e)]
    by_cases hx' : x+1 < e
    · rw [ite_eq_left hx']
      simp [pow_succ]
      ring
    · rw [ite_eq_right hx',maxD_zero,← bottom_last p.balance hsum,← show x+1=e by omega, pow_succ]
      simp
      ring
  · refine ⟨e,by omega,?_,by omega⟩
    intro x hx
    simp [bottomRow,hx,hz]

theorem to_rows (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hsum : l * geom ρ e = R) :
    ∃ B T, Rows N r e g (value g R l r) ρ M B T := by
  let d := maxD N ρ R l M
  let c := tailC r (value g R l r) M d
  have hN := b.length
  have hd : ∀ x y, x ≤ y → y ≤ N+r+1 → d x ≤ d y := fun _ _ h h' => maxD_mono p b h h'
  have hc : ∀ i, i ≤ N → d (i+r) ≤ c i ∧ c i ≤ d (i+r+1) :=
    fun _ hi => tailC_bounds p b hi
  have hscale : ∀ j, j ≤ r+1 → d (N+j) = ρ * d j := fun _ hj => maxD_scale p b hj
  have hscale0 := hscale 0 (by omega)
  rw [Nat.add_zero] at hscale0
  refine ⟨bottomRow e ρ l d,topRow r d c,by omega,p.value_pos,p.g_one,p.hρ,b.init,b.final,
    fun _ hi => b.positive p.hs.le hi,fun _ hi => b.strict p.hs hi,b.upper,b.first 0 (by omega),
    ?_,?_,fun _ hi => bottom_sum p b hsum hi,fun i _ => top_sum _ _ _ _ i,
    fun _ hi => top_step hd hc hi,fun _ hi => bottom_step p b hsum hi,?_,?_,?_⟩
  · intro i hi j _
    have hl := p.hl
    have hp := p.rho_pos
    unfold bottomRow
    split
    · split <;> positivity
    · exact maxD_pos p b (by omega)
  · intro i hi j hj
    have h := top_sorted hd hc hi 0 j (by omega) hj
    simp only [topRow, Nat.zero_lt_succ, ite_true, Nat.add_zero] at h
    exact (maxD_pos p b (show i ≤ N+r+1 by omega)).trans_le h
  · intro i _
    simp [bottomRow,topRow]
  · intro j _
    unfold bottomRow
    split
    · rw [ite_eq_right (by omega : N ≠ 0),ite_eq_left (rfl : (0:ℕ) = 0)]
      ring
    · exact hscale0
  · intro j hj
    unfold topRow
    split
    · rw [zero_add]
      exact hscale j (by omega)
    · exact tailC_scale p b

/-- All starts, from the exact formulas in the paper. -/
theorem period_rows (hbig : Large r G ρ) (he : 0 < e) (hne : 0 < r ∨ 1 < e)
    (hr : R = 1 - 1 / geom ρ⁻¹ (e+1)) (hl : l = (ρ⁻¹)^e / geom ρ⁻¹ (e+1))
    (hg : 2-R-l ≤ g) (hg' : g ≤ G) :
    ∃ N M B T, LeastPower ρ g N ∧ Rows N r e g (value g R l r) ρ M B T := by
  have hp : 0 < ρ := by linarith only [hbig.1]
  obtain ⟨hr',hl'⟩ := Prefix.roots hp e
  obtain ⟨hR,_,hl0,hle,hbal,hsum,hlt⟩ :=
    Prefix.geom_bounds he hp (hr.trans hr') (hl.trans hl')
  obtain ⟨N,s,M,hN,p,b⟩ :=
    parameter_path hbig hR hl0 hle (loss_pos hR hle (hne.imp_right hlt)) hbal hg hg'
  obtain ⟨B,T,h⟩ := to_rows p b hsum
  exact ⟨N,M,B,T,hN,h⟩


end
end Transition.Window
