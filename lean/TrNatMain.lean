import TrNatCuts
import TrNatPeak
import TrNatClosed
import TrNatArithmetic
import TrNatAffine
import TrNatRows

namespace Transition.Natural
open Triples
variable {ℓ r : ℕ}

theorem supply_all (hl : 0 < ℓ) {G : ℝ} (large : 64 ≤ G) {s : ℕ} (hs : 0 < s) :
    ∃ W, realized ℓ r (base r G) G W ∧
      base r G * G^s ≤ W ∧ W ≤ 4 * base r G * G^(2*s) := by
  obtain ⟨M,B,T,rows,res⟩ := witness_rows_all (r:=r) hl large hs
  obtain ⟨W,hw,lo,hi⟩ := from_rows hl rows res (by linarith [base_height r large])
  rw [two_mul,pow_add]
  exact ⟨W,hw,lo,hi⟩

theorem provide (hl : 0 < ℓ) : Supply ℓ r :=
  fun large _ hs => supply_all hl large (by omega)

theorem require_bands (hl : 0 < ℓ) : Necessary ℓ r :=
  fun near z => bands hl near z

theorem unbounded_cuts (hl : 0 < ℓ) :
    ¬ ∃ D : ℕ, ∀ a b, ∃ S : Finset ℝ, S.card ≤ D ∧ Cuts (spectrum ℓ r a b) S :=
  no_uniform_cuts (require_bands hl) (provide hl)

theorem model_nonsemialgebraic (hl : 0 < ℓ) :
    ¬ Semi (spectrum ℓ r) :=
  not_semi (require_bands hl) (provide hl)

def external (ℓ r : ℕ) : Prop :=
  ∀ a b W, triple ℓ r a b (W-1) ↔ AffineSpectrum ℓ r a b W

theorem arithmetic_nonsemialgebraic (hl : 0 < ℓ) (H : external ℓ r) :
    ¬ Semi (triple ℓ r) :=
  transfer (fun a b w => (H a b w).trans (spectrum_iff_affine hl).symm)
    (model_nonsemialgebraic hl)

end Transition.Natural
