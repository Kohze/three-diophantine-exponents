import TrWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Construction of the sequences satisfying the window criterion.
The parameters are free except for an explicit bound on the dilation.
The least natural exponent with ρ ≤ g^N represents the ceiling logarithm,
including when ρ is an exact integral power of g. -/

namespace Transition.Window

noncomputable section

variable {N k r t i j e : ℕ} {ρ R l g s G : ℝ} {M : ℕ → ℝ}

/-- The two end stretches have length k. The middle stretch has length t. -/
def sums (k t : ℕ) (g s : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => (if i < k ∨ k+t ≤ i then g else s) * sums k t g s i

theorem stretch {x : ℝ} {n : ℕ}
    (h : ∀ j, j < n → M (i+j+1) = x * M (i+j)) : M (i+n) = x^n * M i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, h n (by omega), ih (fun j hj => h j (by omega)),
        pow_succ', mul_assoc]

theorem sums_final (k t : ℕ) (g s : ℝ) :
    sums k t g s (2*k+t) = g^(2*k) * s^t := by
  let m := sums k t g s
  have h1 : m (0+k) = g^k * m 0 := by
    apply stretch
    intro j hj
    rw [show m (0+j+1) = _ from sums.eq_2 _ _ _ _ _, ite_eq_left (by omega)]
  have h2 : m (k+t) = s^t * m k := by
    apply stretch
    intro j hj
    rw [show m (k+j+1) = _ from sums.eq_2 _ _ _ _ _, ite_eq_right (by omega)]
  have h3 : m (k+t+k) = g^k * m (k+t) := by
    apply stretch
    intro j hj
    rw [show m (k+t+j+1) = _ from sums.eq_2 _ _ _ _ _, ite_eq_left (by omega)]
  rw [zero_add, show m 0 = 1 by rfl, mul_one] at h1
  change m (2*k+t) = _
  rw [show 2*k+t = k+t+k by omega, h3, h2, h1, two_mul, pow_add]
  ring

theorem sums_path (hs : 1 < s) (hsg : s ≤ g) (ht : g^(2*(r+2)) * s^t = ρ) :
    Path (2*(r+2)+t) r g s ρ (sums (r+2) t g s) := by
  let m := sums (r+2) t g s
  have hm : ∀ i, 0 < m i := by
    intro i
    induction i with
    | zero => exact one_pos
    | succ i ih =>
      unfold m at *
      rw [sums]
      apply mul_pos _ ih
      split <;> linarith
  refine ⟨by omega,rfl,(sums_final _ _ _ _).trans ht,?_,?_,?_,?_⟩
  · intro i _
    rw [sums]
    exact mul_le_mul_of_nonneg_right (by split <;> first | exact hsg | exact le_rfl) (hm i).le
  · intro i _
    rw [sums]
    exact mul_le_mul_of_nonneg_right (by split <;> first | exact hsg | exact le_rfl) (hm i).le
  · intro i hi
    rw [sums, ite_eq_left (Or.inl hi)]
  · intro i hi _
    rw [sums, ite_eq_left (by omega)]

def LeastPower (ρ g : ℝ) (N : ℕ) : Prop :=
  ρ ≤ g^N ∧ ∀ n : ℕ, n < N → g^n < ρ

theorem least_power (ρ : ℝ) (hg : 1 < g) : ∃ N, LeastPower ρ g N := by
  have hex : ∃ n : ℕ, ρ ≤ g^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ρ hg
    exact ⟨n,hn.le⟩
  exact ⟨Nat.find hex,Nat.find_spec hex, fun _ hn => lt_of_not_ge (Nat.find_min hex hn)⟩

theorem middle_ratio (hg : 1 < g) (ht : 0 < t)
    (hn : LeastPower ρ g (2*k+t)) :
    ∃ s : ℝ, 1 < s ∧ s ≤ g ∧ g^(2*k)*s^t = ρ ∧ (g/s)^t ≤ g := by
  have hg' : 0 < g := by linarith
  have hpow : 0 < g^(2*k) := by positivity
  have hx : 1 < ρ / g^(2*k) := by
    rw [one_lt_div hpow]
    exact hn.2 (2*k) (by omega)
  let x := ρ / g^(2*k)
  have hx' : 0 < x := by unfold x; linarith
  let y := x ^ (↑t : ℝ)⁻¹
  have hy : 0 < y := Real.rpow_pos_of_pos hx' _
  have hyt : y^t = x := Real.rpow_inv_natCast_pow hx'.le ht.ne'
  have hy1 : 1 < y := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) hy.le ht.ne').mp
    rw [one_pow,hyt]
    exact hx
  have he : g^(2*k) * y^t = ρ := by
    rw [hyt]
    exact mul_div_cancel₀ _ hpow.ne'
  refine ⟨y,hy1,?_,he,?_⟩
  · apply le_of_pow_le_pow_left₀ ht.ne' hg'.le
    apply le_of_mul_le_mul_left _ hpow
    rw [he, ← pow_add]
    exact hn.1
  · rw [div_pow, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hpow
    rw [← pow_add, mul_left_comm, he]
    have h := hn.2 (2*k+t-1) (by omega)
    have h' := mul_lt_mul_of_pos_left h hg'
    rw [← pow_succ', show 2*k+t-1+1 = 2*k+t by omega] at h'
    exact h'.le


/-- Adequacy conditions for a uniformly chosen lower bound on ρ.
Here T is any natural number exceeding 8kG². -/
def Large (r : ℕ) (G ρ : ℝ) : Prop :=
  16 ≤ ρ ∧ ((r : ℝ)+2) * G^r ≤ ρ ∧
  ∃ T : ℕ, 8*((r : ℝ)+2)*G^2 ≤ T ∧ G^(2*(r+2)+T) < ρ

theorem large_eventually (r : ℕ) (G : ℝ) :
    ∃ B : ℝ, ∀ ρ, B ≤ ρ → Large r G ρ := by
  obtain ⟨T,hT⟩ := exists_nat_gt (8*((r : ℝ)+2)*G^2)
  refine ⟨max (max 16 (((r : ℝ)+2)*G^r)) (G^(2*(r+2)+T)+1), fun ρ h => ?_⟩
  rw [max_le_iff,max_le_iff] at h
  exact ⟨h.1.1,h.1.2,T,hT.le,by linarith only [h.2]⟩

theorem loss_pos (hr : 0 < R) (hl : l ≤ R) (hne : 0 < r ∨ l < R) :
    0 < loss r R l := by
  unfold loss
  rcases hne with hr'|hl'
  · linarith only [mul_pos (Nat.cast_pos.mpr hr' : (0 : ℝ) < r) hr,hl]
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hr.le,hl']

theorem parameter_path (hbig : Large r G ρ) (hr : 0 < R) (hl : 0 < l)
    (hlr : l ≤ R) (hd : 0 < loss r R l) (hbal : ρ * R = 1-l)
    (hg : 2-R-l ≤ g) (hg' : g ≤ G) :
    ∃ N s M, LeastPower ρ g N ∧ Parameters r g R l ρ s ∧ Path N r g s ρ M := by
  obtain ⟨hρ,hsmall,T,hT,hT'⟩ := hbig
  have hρ' : 1 < ρ := by linarith only [hρ]
  have hR : R < 1/16 := by
    linarith only [mul_le_mul_of_nonneg_right hρ hr.le, hbal, hl]
  have hg1 : 15/8 ≤ g := by linarith only [hg,hR,hlr]
  have hg2 : 1 < g := by linarith only [hg1]
  have hg3 : 0 < g := by linarith only [hg2]
  obtain ⟨N,hN⟩ := least_power ρ hg2
  have hlen : 2*(r+2)+T < N := by
    have hu := pow_le_pow_left₀ hg3.le hg' (2*(r+2)+T)
    exact (pow_lt_pow_iff_right₀ hg2).mp (hu.trans_lt (hT'.trans_le hN.1))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2*(r+2) ≤ N by omega)
  subst N
  obtain ⟨s,hs,hsg,hprod,hratio⟩ := middle_ratio hg2 (by omega : 0 < t) hN
  have ht' : 8*((r : ℝ)+2)*g^2 ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg3.le hg' 2) (by positivity))
      (hT.trans (Nat.cast_le.mpr (by omega)))
  have hsm : ((r : ℝ)+2)*R*g^r ≤ 1 := by
    calc
      _ = ((r : ℝ)+2)*g^r * R := by ring
      _ ≤ ρ * R := mul_le_mul_of_nonneg_right
        (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg3.le hg' r)
          (by positivity)) hsmall) hr.le
      _ ≤ 1 := by linarith only [hbal,hl]
  refine ⟨_,s,_,hN,?_,sums_path hs hsg hprod⟩
  exact ⟨hg1,hr,hl,by linarith only [hR,hlr],hρ',hg,hd,hbal,hsm,hs,
    middle_gap (by linarith only [hs]) hg2 hratio ht' hd.le⟩

/-- All window comparisons at once, from the dilation and scalar identities. -/
theorem construction (hbig : Large r G ρ) (hr : 0 < R) (hl : 0 < l)
    (hlr : l ≤ R) (hne : 0 < r ∨ l < R) (hbal : ρ * R = 1-l)
    (hg : 2-R-l ≤ g) (hg' : g ≤ G) :
    ∃ N s M, LeastPower ρ g N ∧ Parameters r g R l ρ s ∧ Path N r g s ρ M ∧
      ∀ i, 1 ≤ i → i ≤ N → Fits r i (value g R l r * M i) (D N ρ l M) ∧
        (value g R l r * M i = ∑ j ∈ Finset.range (r+2), D N ρ l M (i+j) ↔ i+r = N) := by
  obtain ⟨N,s,M,hN,p,b⟩ :=
    parameter_path hbig hr hl hlr (loss_pos hr hlr hne) hbal hg hg'
  exact ⟨N,s,M,hN,p,b,fun _ hi hi' => all_windows p b hi hi'⟩


end
end Transition.Window
