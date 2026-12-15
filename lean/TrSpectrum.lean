import TrCurves
import TrRowCount
import TrWindowExist

/-! Compactness is needed only for finite pairs. We work explicitly with
the Euclidean closure of the finite pairs of extrema of positive periods.
No arithmetic correspondence is posited or used inside the formal proof. -/

namespace Transition
open Row.Path Window Filter Topology
noncomputable section

/-- Finite-height point with quotient g, dilation L and c top excursions.
Both bounds are attained and all vertices satisfy them. -/
def Realized (ℓ r : ℕ) (a g L : ℝ) (c : ℕ) : Prop :=
  0 < a ∧ ∃ (q : Row.Path (ℓ+1+(r+2))) (w : ℕ),
    q.Period w L ∧ q.Band (ℓ+1) (r+2) a g ∧ q.excursions (ℓ+1) 0 w = c ∧
    (∃ i, i < w ∧ q.U i (ℓ+1) (r+2) = a * q.M i (ℓ+1)) ∧
    (∃ i, i < w ∧ q.U i (ℓ+1) (r+2) = a*g * q.M i (ℓ+1))

/-- The finite part of the spectrum in the two raw exponent coordinates. -/
def Spectrum (ℓ r : ℕ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A g L c, Realized ℓ r A g L c ∧
      |A-a| < ε ∧ |A*g-b| < ε

def envelope (ℓ r : ℕ) (a b : ℝ) : Prop :=
  IsLeast {y : ℝ | Spectrum ℓ r a y} b

def admissibleIndex (ℓ r : ℕ) : Prop := 0 < ℓ ∧ (0 < r ∨ 1 < ℓ)

/-- A sufficient explicit cutoff. The constant grows quickly with r and G. -/
def cutoff (r : ℕ) (G : ℝ) :=
  max 16 (max ((r:ℝ)+2) (8*((r:ℝ)+2)*G^(2*r)))

def Ready (r : ℕ) (G ρ : ℝ) : Prop :=
  cutoff r G < ρ ∧ Large r G ρ

variable {ℓ r c : ℕ} {a b g g' x y ρ L G : ℝ}

theorem cutoff_spec (h : cutoff r G < ρ) :
    16 < ρ ∧ (r : ℝ)+2 < ρ ∧ Wide r G ρ := by
  simp only [cutoff,max_lt_iff] at h
  exact ⟨h.1,h.2.1,h.1.le,h.2.2⟩

theorem ready_eventually (r : ℕ) (G : ℝ) :
    ∃ B, ∀ ρ : ℝ, B ≤ ρ → Ready r G ρ := by
  obtain ⟨b,hb⟩ := large_eventually r G
  exact ⟨max b (cutoff r G + 1),fun _ h =>
    ⟨by linarith [(max_le_iff.mp h).2],hb _ (max_le_iff.mp h).1⟩⟩

theorem Realized.mem (w : Realized ℓ r a g L c) : Spectrum ℓ r a (a*g) :=
  fun _ h => ⟨a,g,L,c,w,by simpa,by simpa⟩

theorem Realized.quotient (w : Realized ℓ r a g L c) : 1 ≤ g := by
  obtain ⟨ha,q,_,_,band,_⟩ := w
  exact band.growth (by omega) (by omega) ha

theorem Realized.height (w : Realized ℓ r a g L c) (hl : 0 < ℓ) :
    a ≤ rightArc r g := by
  have hg := w.quotient
  obtain ⟨_,q,_,per,band,_⟩ := w
  exact (per.universal hl le_rfl hg band).1

theorem Realized.strict (w : Realized ℓ r a g L c) (idx : admissibleIndex ℓ r)
    (ha : 1 < a) : a < rightArc r g := by
  have hg := w.quotient
  obtain ⟨_,q,_,per,band,_⟩ := w
  exact (per.universal idx.1 le_rfl hg band).2 idx.2 ha

theorem Realized.count (w : Realized ℓ r a g L c) : L ≤ g^c := by
  obtain ⟨ha,q,_,per,band,hc,_⟩ := w
  rw [← hc]
  exact per.excursion_bound (by omega) le_rfl ha band _

theorem widen {n m k : ℕ} {q : Row.Path n} (band : q.Band m k a g)
    (hd : m ≤ n) (ha : 0 < a) (hg : g ≤ g') : q.Band m k a g' := by
  intro t
  exact ⟨(band t).1,(band t).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg ha.le) (q.M_nonneg t hd))⟩

theorem high_strict (r : ℕ) (hg : 2 ≤ g) : 1 < rightArc r g := by
  have hm := (cap_mono (by linarith : 1 ≤ g) (by linarith : 0 ≤ g)).monotone (Nat.zero_le r)
  rw [cap_zero] at hm
  exact lt_of_lt_of_le (by linarith) hm

theorem high_unattained (idx : admissibleIndex ℓ r) (hg : 2 ≤ g) :
    ¬ Realized ℓ r (rightArc r g) g L c :=
  fun h => (h.strict idx (high_strict r hg)).false

/-- Any weak upper bound on periodic minima for a fixed band quotient x
excludes points strictly above the bound and below the corresponding ray. -/
theorem exclude_ray (mem : Spectrum ℓ r a b) (hx : 0 < x)
    (hax : b < a*x) (hlim : ∀ A g L c, Realized ℓ r A g L c → g ≤ x → A ≤ y) :
    a ≤ y := by
  by_contra! h
  let ε := min (a-y) ((a*x-b)/(1+x))
  have ep : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  obtain ⟨A,z,L,c,w,u,v⟩ := mem ε ep
  have h1 : ε ≤ a-y := min_le_left _ _
  have h2 : ε*(1+x) ≤ a*x-b :=
    (le_div_iff₀ (by linarith : 0 < 1+x)).mp (min_le_right _ _)
  have haa := (abs_lt.mp u).1
  have hz : z ≤ x := by
    apply le_of_mul_le_mul_left _ w.1
    linarith only [(abs_lt.mp v).2, h2, mul_lt_mul_of_pos_right haa hx]
  linarith only [haa,h1,hlim A z L c w hz]

theorem high_lower (hl : 0 < ℓ) (hg : 2 ≤ g) (mem : Spectrum ℓ r (rightArc r g) b) :
    rightArc r g * g ≤ b := by
  by_contra! h
  obtain ⟨z,hlo,hhi,hh⟩ := slightly_left continuousAt_id
    (show (1:ℝ) < g by linarith) h
  change b < rightArc r g * z at hh
  have bound : rightArc r g ≤ rightArc r z := by
    apply exclude_ray mem (by linarith) hh
    intro A y L c w hy
    refine (w.height hl).trans ?_
    rcases eq_or_lt_of_le hy with he|ht
    · exact he ▸ le_rfl
    · exact (right_strict r (zero_lt_one.trans_le w.quotient) ht).le
  exact (not_lt_of_ge bound) (right_strict r (by linarith) hhi)

theorem left_lower (idx : admissibleIndex ℓ r) (large : cutoff r 2 < ρ)
    (mem : Spectrum ℓ r (leftArc ℓ r ρ) b) :
    leftArc ℓ r ρ * ratio ℓ ρ ≤ b := by
  by_contra! h
  have hρ := (cutoff_spec large).1
  obtain ⟨z,hlo,hhi,hh⟩ := slightly_left
    (ratio_cont ℓ (by linarith : 0 < ρ)) large h
  obtain ⟨hz,hk,hwide⟩ := cutoff_spec hlo
  obtain ⟨ratioPos,ratio2⟩ := ratio_bounds idx.1 hz.le
  have bound : leftArc ℓ r ρ ≤ leftArc ℓ r z := by
    apply exclude_ray mem (by linarith : 0 < ratio ℓ z) hh
    rintro A y L c ⟨ha,q,_,per,band,_⟩ hy
    exact (per.sharp idx.1 le_rfl idx.2 hwide
      (R:=remMass ℓ z) (l:=leastMass ℓ z) rfl rfl le_rfl ratio2.le
      (Or.inl rfl) (widen band (by omega) ha hy)).1
  exact (not_lt_of_ge bound) (left_strict idx.1 hz.le hk hhi)

end
end Transition
