import TrMain
import TrWindowCorner

/-! One-sided derivatives of the lower boundary of the closed spectrum
of positive periods, independent of any arithmetic correspondence. -/

namespace Transition.Window.Corner
open Filter Topology

noncomputable section

def boundary (e r : ℕ) (a : ℝ) : ℝ := sInf {b : ℝ | Spectrum e r a b}

theorem boundary_eq {e r : ℕ} {a b : ℝ} (h : envelope e r a b) :
    boundary e r a = b := h.csInf_eq

theorem boundary_corner {e r : ℕ} (idx : admissibleIndex e r) :
    HasDerivWithinAt (boundary e r) (2 + seam r / lowSpeed e r)
      (Set.Iio (seam r)) (seam r) ∧
    HasDerivWithinAt (boundary e r) (2 + seam r / highSpeed r)
      (Set.Ioi (seam r)) (seam r) ∧
    2 + seam r / lowSpeed e r < 2 + seam r / highSpeed r ∧
    ¬ DifferentiableAt ℝ (boundary e r) (seam r) := by
  apply graph idx.1 idx.2
  · obtain ⟨B,hB⟩ := ready_eventually r 2
    filter_upwards [eventually_ge_atTop B] with ρ hρ
    rw [boundary_eq (left_boundary idx (hB ρ hρ)).1, mul_comm]
  · intro g hg
    rw [boundary_eq (right_boundary idx hg).1, mul_comm]

end
end Transition.Window.Corner
