import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Transition

noncomputable def geom (g : ℝ) (r : ℕ) : ℝ := ∑ j ∈ Finset.range r, g^j
noncomputable def cap (g v : ℝ) (r : ℕ) : ℝ := geom g r + v * g^r

end Transition
