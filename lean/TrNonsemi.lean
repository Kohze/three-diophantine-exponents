import TrRowRepeat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-!
# The dilation triples are not semialgebraic

Semialgebraic here means any finite Boolean combination of real polynomial
weak inequalities in three variables. Specializing the first two variables
gives ordinary real polynomials. Their signs cannot change past their last
roots, whereas a power progression leaves gaps arbitrarily far out.
-/

namespace Transition

noncomputable section

namespace Triples

def coord (a b L : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then a else if i = 1 then b else L

inductive Semi : (ℝ → ℝ → ℝ → Prop) → Prop where
  | atom (p : MvPolynomial (Fin 3) ℝ) :
      Semi (fun a b L => 0 ≤ MvPolynomial.eval (coord a b L) p)
  | compl {P : ℝ → ℝ → ℝ → Prop} (hp : Semi P) :
      Semi (fun a b L => ¬ P a b L)
  | inter {P Q : ℝ → ℝ → ℝ → Prop} (hp : Semi P) (hq : Semi Q) :
      Semi (fun a b L => P a b L ∧ Q a b L)
  | union {P Q : ℝ → ℝ → ℝ → Prop} (hp : Semi P) (hq : Semi Q) :
      Semi (fun a b L => P a b L ∨ Q a b L)


theorem specialize (p : MvPolynomial (Fin 3) ℝ) (a b : ℝ) :
    ∃ q : Polynomial ℝ, ∀ L, MvPolynomial.eval (coord a b L) p = Polynomial.eval L q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C c, fun L => by rw [MvPolynomial.eval_C, Polynomial.eval_C]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u+v, fun L => by rw [map_add, hu, hv, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    let v : Polynomial ℝ :=
      if i = 0 then Polynomial.C a else if i = 1 then Polynomial.C b else Polynomial.X
    refine ⟨u*v, ?_⟩
    intro L
    rw [map_mul, hu, MvPolynomial.eval_X, Polynomial.eval_mul]
    unfold coord v
    split_ifs <;> simp

theorem signs (p : Polynomial ℝ) :
    ∃ B : ℝ, ∀ x y, B < x → x ≤ y → (0 ≤ Polynomial.eval x p ↔ 0 ≤ Polynomial.eval y p) := by
  by_cases hp : p = 0
  · subst p
    exact ⟨0, by simp⟩
  obtain ⟨B,hB⟩ := (Polynomial.finite_setOfPred_isRoot hp).exists_le
  refine ⟨B, ?_⟩
  intro x y hx hxy
  have noroot : ∀ z ∈ Set.Icc x y, Polynomial.eval z p ≠ 0 := by
    intro z hz h
    exact (hB z h).not_gt (hx.trans_le hz.1)
  constructor
  · intro h
    by_contra! h'
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy p.continuous.continuousOn
      (show 0 ∈ Set.Icc (Polynomial.eval y p) (Polynomial.eval x p) from ⟨h'.le, h⟩)
    exact noroot z hz he
  · intro h
    by_contra! h'
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy p.continuous.continuousOn
      (show 0 ∈ Set.Icc (Polynomial.eval x p) (Polynomial.eval y p) from ⟨h'.le, h⟩)
    exact noroot z hz he

theorem Semi.stable {P : ℝ → ℝ → ℝ → Prop} (hp : Semi P) (a b : ℝ) :
    ∃ B : ℝ, ∀ x y, B < x → x ≤ y → (P a b x ↔ P a b y) := by
  induction hp with
  | atom p =>
    obtain ⟨q,hq⟩ := specialize p a b
    obtain ⟨B,hB⟩ := signs q
    exact ⟨B, fun x y hx hxy => by simpa only [hq] using hB x y hx hxy⟩
  | compl _ ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨B, fun x y hx hxy => not_congr (hB x y hx hxy)⟩
  | inter _ _ ih ih' =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := ih'
    exact ⟨max B C, fun x y hx hxy =>
      and_congr (hB x y ((le_max_left _ _).trans_lt hx) hxy)
        (hC x y ((le_max_right _ _).trans_lt hx) hxy)⟩
  | union _ _ ih ih' =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := ih'
    exact ⟨max B C, fun x y hx hxy =>
      or_congr (hB x y ((le_max_left _ _).trans_lt hx) hxy)
        (hC x y ((le_max_right _ _).trans_lt hx) hxy)⟩

/-- Distinct positive powers keep leaving gaps above every real cutoff. -/
theorem power_fiber {P : ℝ → ℝ → ℝ → Prop} {a b ρ : ℝ} (hρ : 1 < ρ)
    (fiber : ∀ L, P a b L ↔ ∃ j : ℕ, 0 < j ∧ L = ρ^j) : ¬ Semi P := by
  intro h
  obtain ⟨B,hB⟩ := h.stable a b
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max B 1) hρ
  have hn' : 0 < n := by
    by_contra! z
    rw [show n = 0 by omega, pow_zero] at hn
    exact hn.not_ge (le_max_right _ _)
  have he := (fiber _).mpr ⟨n,hn',rfl⟩
  obtain ⟨z,hlo,hhi⟩ := exists_between (pow_lt_pow_right₀ hρ (Nat.lt_succ_self n))
  have hz := (hB _ z ((le_max_left _ _).trans_lt hn) hlo.le).mp he
  obtain ⟨k, _, rfl⟩ := (fiber _).mp hz
  by_cases hk : k ≤ n
  · exact hlo.not_ge (pow_le_pow_right₀ hρ.le hk)
  · exact hhi.not_ge (pow_le_pow_right₀ hρ.le (by omega))

end Triples

/-- The two raw exponents a and b together with the specified dilation L.
The coordinates are the minimum and peak of the affine periodic path. -/
def periodTriples (ℓ r : ℕ) (a b L : ℝ) : Prop :=
  ∃ g c, AffineRealized ℓ r a g L c ∧ b = a*g

theorem triple_fiber {ℓ r : ℕ} {ρ : ℝ} (hl : 1 < ℓ) (ready : Ready r 2 ρ) (L : ℝ) :
    periodTriples ℓ r (leftArc ℓ r ρ) (leftArc ℓ r ρ * ratio ℓ ρ) L ↔
      ∃ j : ℕ, 0 < j ∧ L = ρ ^ j := by
  rw [← left_dilations_affine hl ready]
  constructor
  · rintro ⟨g,c,w,he⟩
    have hg := mul_left_cancel₀ (realized_iff_affine.mpr w).1.ne' he
    rw [hg]
    exact ⟨c,w⟩
  · rintro ⟨c,w⟩
    exact ⟨_,c,w,rfl⟩

/-- For every codimension m = ℓ+1 ≥ 3 and every top size k = r+2,
the triples of periodic extrema and dilation are not semialgebraic. -/
theorem periodTriples_not_semialgebraic {ℓ : ℕ} (r : ℕ) (hl : 1 < ℓ) :
    ¬ Triples.Semi (periodTriples ℓ r) := by
  obtain ⟨B,hB⟩ := ready_eventually r 2
  have ready := hB B le_rfl
  have hρ : 1 < B := by linarith only [(cutoff_spec ready.1).1]
  exact Triples.power_fiber hρ (triple_fiber hl ready)

end
end Transition
