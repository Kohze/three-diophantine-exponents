import TrNatClosure
import TrArithmetic

namespace Transition.Natural
open Arithmetic Triples
noncomputable section

/-- Uniform k-plane exponent and the two successive ordinary exponents,
all for the same unit vector. -/
def triple (ℓ r : ℕ) (a b c : ℝ) : Prop :=
  ∃ u : Fin (r+2+(ℓ+1)) → ℝ, valid u ∧
    IsLUB {w : ℝ | ∃ Y : ℝ, 1 ≤ Y ∧ ∀ X, Y ≤ X → soluble (r+2) u w X} a ∧
    IsLUB {w : ℝ | ∀ Y : ℝ, 1 ≤ Y → ∃ X, Y ≤ X ∧ soluble (r+2) u w X} b ∧
    IsLUB {w : ℝ | ∀ Y : ℝ, 1 ≤ Y → ∃ X, Y ≤ X ∧ soluble (r+3) u w X} c

/-- The arithmetic theorem is supplied externally, with the third coordinate shifted
by one in the periodic path model. -/
def jointCorrespondence (ℓ r : ℕ) : Prop :=
  ∀ a b W, triple ℓ r a b (W-1) ↔ spectrum ℓ r a b W

theorem shift_poly (p : MvPolynomial (Fin 3) ℝ) :
    ∃ q : MvPolynomial (Fin 3) ℝ, ∀ a b x,
      MvPolynomial.eval (coord a b x) q = MvPolynomial.eval (coord a b (x-1)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c,by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun _ _ _ => by rw [map_add,hu,hv,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    let v : MvPolynomial (Fin 3) ℝ :=
      if i=0 ∨ i=1 then MvPolynomial.X i else MvPolynomial.X i - 1
    refine ⟨u*v,fun a b x => ?_⟩
    rw [map_mul,hu,map_mul,MvPolynomial.eval_X]
    have h : MvPolynomial.eval (coord a b x) v = coord a b (x-1) i := by
      unfold v
      by_cases h0 : i = 0
      · simp [h0,coord]
      by_cases h1 : i = 1
      · simp [h1,coord]
      simp [coord,h0,h1]
    rw [h]

theorem shift_semi {P : ℝ → ℝ → ℝ → Prop} (h : Semi P) :
    Semi (fun a b x => P a b (x-1)) := by
  induction h with
  | atom p =>
    obtain ⟨q,hq⟩ := shift_poly p
    have e : (fun a b x => 0 ≤ MvPolynomial.eval (coord a b (x-1)) p) =
        (fun a b x => 0 ≤ MvPolynomial.eval (coord a b x) q) := by
      funext a b x
      rw [hq]
    rw [e]
    exact .atom q
  | compl _ ih => exact .compl ih
  | inter _ _ ih ih' => exact .inter ih ih'
  | union _ _ ih ih' => exact .union ih ih'

theorem transfer {ℓ r : ℕ} (H : jointCorrespondence ℓ r)
    (z : ¬ Semi (spectrum ℓ r)) : ¬ Semi (triple ℓ r) := by
  intro h
  have e : (fun a b W => triple ℓ r a b (W-1)) = spectrum ℓ r := by
    funext a b W
    exact propext (H a b W)
  exact z (e ▸ shift_semi h)

end
end Transition.Natural
