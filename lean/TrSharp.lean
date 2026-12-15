import TrTwo
import TrRowTour
import TrPrefixParams
import TrWindowBounds

namespace Transition.Row.Path
open Transition.Ledger Transition.Prefix Transition.Window

variable {n ℓ r N : ℕ} {a g G R l L ρ : ℝ} {q : Row.Path n}

/-- Rigidity at the proposed optimum. All hypotheses on cyclic prefixes
are discharged using the legal moves, without assuming sampled records. -/
theorem Period.many (per : q.Period N L) (hp : Params ℓ ρ R l)
    (hd : ℓ+1+(r+2) ≤ n) (b : Target r g R l) (ha : 1 < a)
    (band : q.Band (ℓ+1) (r+2) a g) (reg : Regime g R l L ρ)
    (good : value g R l r ≤ a) :
    a = value g R l r ∧ ∃ d : ℕ, 0 < d ∧ L = ρ ^ d := by
  have dim := hp.dim
  obtain ⟨ι, ft, B, late, j, w, prod⟩ :=
    per.tour (ℓ:=ℓ) (by omega) (by omega) (2*N*r)
  let : Fintype ι := ft
  have v := fun i (hh : B.h i + 1 < ℓ) =>
    (B.block i).prefix_data per hh hd b ha band good reg (late i)
  let C := B.cycle (R:=R) (l:=l) (by omega) (by omega)
    (fun i hi => ⟨(v i hi).1,(v i hi).2.1,(v i hi).2.2.1⟩)
  obtain ⟨i,hi⟩ := B.first
  have hci : C.h i = 1 := congrArg (· + 1) hi
  have hv := (rigidity hp C i).2.2.1 hci
  exact ⟨(v i (by omega)).2.2.2 hv.1 hv.2.1, power hp C j w per.dilation prod.symm⟩

/-- A common explicit sufficient bound for the chain and the prefix estimates. -/
def Wide (r : ℕ) (G ρ : ℝ) : Prop :=
  16 ≤ ρ ∧ 8*((r : ℝ)+2)*G^(2*r) < ρ

theorem Wide.target (big : Wide r G ρ) (hr : 0 < R) (hl : 0 < l)
    (hlr : l ≤ R) (root : ρ * R = 1-l)
    (hlo : 2-R-l ≤ g) (hhi : g ≤ G) :
    Target r g R l ∧ loss r R l * g^r * (1+(1+loss r R l)*g^r) < 1 := by
  obtain ⟨hρ,hsize⟩ := big
  have hR : R < 1/16 := by nlinarith
  have hg : 15/8 ≤ g := by linarith
  have h1 : 1 ≤ g := by linarith
  have hx : 1 ≤ g^r := one_le_pow₀ h1
  have gy : g^(2*r) ≤ G^(2*r) := pow_le_pow_left₀ (by linarith) hhi _
  have ht := mul_lt_mul_of_pos_right hsize hr
  have hpos : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ loss r R l := by
    unfold loss
    nlinarith
  have hh : 8 * loss r R l * (g^r*g^r) < 1 := by
    have low : 8 * loss r R l ≤ 8*((r : ℝ)+2)*R := by unfold loss; linarith
    have hh' := mul_le_mul low gy (by positivity) (by positivity)
    simp only [show 2*r = r+r by omega, pow_add] at hh' ht
    linarith only [hh',ht,root,hl]
  have hs : 8*loss r R l*g^r < 1 := by
    have t := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8*loss r R l*g^r by positivity)
    linarith only [t,hh]
  have hu : loss r R l ≤ 1/8 := by nlinarith only [hy,hx,hs]
  refine ⟨⟨hg,hy,hu,?_⟩,?_⟩
  · change 2*loss r R l*g^r < 1
    nlinarith only [hs,hx,hy]
  · have h3 := mul_le_mul_of_nonneg_left
      (show 1+loss r R l ≤ 2 by linarith) (show 0 ≤ loss r R l*(g^r*g^r) by positivity)
    linarith only [h3,hh,hs]

/-- Left sharp bound and the bounded-dilation theorem in one statement.
The count N here is in individual coordinate moves. -/
theorem Period.sharp (per : q.Period N L) (hl : 0 < ℓ)
    (hd : ℓ+1+(r+2) ≤ n) (hne : 0 < r ∨ 1 < ℓ)
    (big : Wide r G ρ) (hR : R = 1 - 1 / geom ρ⁻¹ (ℓ+1))
    (hlam : l = (ρ⁻¹)^ℓ / geom ρ⁻¹ (ℓ+1))
    (hlo : 2-R-l ≤ g) (hhi : g ≤ G)
    (caseSplit : g = 2-R-l ∨ L ≤ ρ)
    (band : q.Band (ℓ+1) (r+2) a g) :
    a ≤ value g R l r ∧
    (a = value g R l r → ρ ≤ L ∧ (1 < ℓ → ∃ d : ℕ, 0 < d ∧ L = ρ^d)) := by
  have h16 := big.1
  have hx : 0 < ρ := by linarith
  obtain ⟨hR',hl'⟩ := roots hx ℓ
  obtain ⟨rp,_,lp,leR,hroot,hsum,_⟩ :=
    geom_bounds hl hx (hR.trans hR') (hlam.trans hl')
  obtain ⟨b,hs⟩ := big.target rp lp leR hroot hlo hhi
  have reg : Regime g R l L ρ := caseSplit.imp_right fun h => ⟨h,hroot⟩
  rcases lt_or_ge a (value g R l r) with lt|good
  · exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  have ha : 1 < a := by
    have hs' := b.small
    have hg := b.scale
    have hp : 1 < g - loss r R l := by unfold loss; linarith
    have hm := (cap_mono (by linarith : 1 ≤ g) (lt_trans zero_lt_one hp).le).monotone
      (Nat.zero_le r)
    rw [cap_zero] at hm
    exact (hp.trans_le hm).trans_le good
  by_cases hm : 1 < ℓ
  · have A := Params.of_root hm (by linarith) hR hlam
    obtain ⟨eq,d,hd',he⟩ := per.many A hd b ha band reg good
    have he' : ρ ≤ L := by
      rw [he]
      simpa using pow_le_pow_right₀ (show 1 ≤ ρ by linarith) (show 1 ≤ d from hd')
    exact ⟨eq.le,fun _ => ⟨he',fun _ => ⟨d,hd',he⟩⟩⟩
  · have he : ℓ=1 := by omega
    subst ℓ
    have he' : l=R := by simpa [geom] using hsum
    clear hlam
    subst l
    obtain ⟨eq,bd⟩ := per.two (by omega) hd b ha band hs hroot reg good
    exact ⟨eq.le,fun _ => ⟨bd,fun h => (hm h).elim⟩⟩

end Transition.Row.Path
