import TrBase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Rigidity from normalized prefix inequalities

The hypotheses are dimension-free in the top rank. For every k ≥ 2, the
comparison in Lemma 5 implies the weaker bound p ≤ R + (y - λ) used here.
All cycle data are invariant under scaling, so a period gives finitely many
states. We write l for λ, s j i for Sᵢˣ/P at block j, and growth j for P'/P.
-/

namespace Transition.Prefix

structure Params (ℓ : ℕ) (ρ R l : ℝ) : Prop where
  dim : 2 ≤ ℓ
  rho : 1 ≤ ρ
  pos : 0 < R
  small : R ≤ 1 / 8
  lam : 0 < l
  rel : ρ * R = 1 - l
  sum : l * geom ρ ℓ = R

structure Cycle (ι : Type*) (ℓ : ℕ) (R l : ℝ) where
  step : ι → ι
  reaches : ∀ j k, ∃ d : ℕ, step^[d] j = k
  h : ι → ℕ
  p : ι → ℝ
  y : ι → ℝ
  growth : ι → ℝ
  s : ι → ℕ → ℝ
  hpos : ∀ j, 1 ≤ h j
  first : ∃ j, h j = 1
  ppos : ∀ j, 0 < p j
  growth_ge : ∀ j, 1 ≤ growth j
  bounds : ∀ j i, 1 ≤ i → i ≤ ℓ → 0 ≤ s j i ∧ s j i ≤ 1
  freeze : ∀ j i, 1 ≤ i → i < h j → i < ℓ → s (step j) i * growth j = s j i
  cash : ∀ j, h j < ℓ → growth j * p j = 1 - y j
  low : ∀ j, h j = 1 → y j ≤ s j 1 * p j
  shift : ∀ j i, h j ≤ i → i < ℓ → (1 - y j) * s (step j) i ≤ p j * s j (i+1) - y j
  comp : ∀ j, h j < ℓ → l ≤ y j ∧ p j ≤ R + (y j - l) ∧ 2 * y j ≤ p j

variable {ι : Type*} {ℓ : ℕ} {ρ R l : ℝ}

private theorem geom_tail (ρ : ℝ) (i : ℕ) :
    geom ρ (i+1) = geom ρ i + ρ ^ i := Finset.sum_range_succ _ _

theorem geom_head (ρ : ℝ) (i : ℕ) :
    geom ρ (i+1) = 1 + ρ * geom ρ i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom_tail ρ (i+1), ih, pow_succ]
    rw [geom_tail] at ih
    linear_combination ρ * ih

private theorem geom_nonneg {ρ : ℝ} (h : 0 ≤ ρ) (i : ℕ) : 0 ≤ geom ρ i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom_tail]
    exact add_nonneg ih (pow_nonneg h i)

namespace Params

variable (A : Params ℓ ρ R l)

include A

theorem rho_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one A.rho

theorem twice : 2 * l ≤ R := by
  have two := A.dim
  obtain ⟨i, hi⟩ : ∃ i, ℓ = i+1+1 := ⟨ℓ-2, by omega⟩
  have h : 2 ≤ geom ρ ℓ := by
    rw [hi, geom_head, geom_head]
    have h₀ := mul_nonneg A.rho_pos.le (geom_nonneg A.rho_pos.le i)
    nlinarith only [A.rho, mul_nonneg A.rho_pos.le h₀]
  rw [← A.sum, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h A.lam.le

theorem last : l * ρ ^ ℓ = 1 - R := by
  have h : geom ρ ℓ + ρ ^ ℓ = 1 + ρ * geom ρ ℓ := by
    rw [← geom_tail, geom_head]
  linear_combination l * h + (ρ - 1) * A.sum + A.rel

end Params

namespace Cycle

variable (C : Cycle ι ℓ R l)

theorem propagate {Q : ι → Prop} {j : ι} (start : Q j)
    (step : ∀ b, Q b → Q (C.step b)) : ∀ k, Q k := by
  intro k
  obtain ⟨d, rfl⟩ := C.reaches j k
  induction d with
  | zero => exact start
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

theorem propagateBack {Q : ι → Prop} {j : ι} (start : Q j)
    (step : ∀ b, Q (C.step b) → Q b) : ∀ k, Q k := by
  intro k
  obtain ⟨d, hd⟩ := C.reaches k j
  have aux : ∀ n b, Q (C.step^[n] b) → Q b := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro b h
      rw [Function.iterate_succ_apply] at h
      exact step b (ih _ h)
  exact aux d k (hd.symm ▸ start)

theorem upper {i : ℕ} (hi : 1 ≤ i) (hi' : i < ℓ) {B : ℝ}
    (reset : ∀ j, C.h j ≤ i → C.s (C.step j) i ≤ B) :
    ∀ j, C.s j i ≤ B := by
  obtain ⟨j, hj⟩ := C.first
  refine C.propagate (Q := fun b => C.s b i ≤ B)
    (reset j (hj.symm ▸ hi)) ?_
  intro b hb
  by_cases h : C.h b ≤ i
  · exact reset b h
  have e := C.freeze b i hi (by omega) hi'
  have sn := (C.bounds (C.step b) i hi hi'.le).1
  have t := mul_le_mul_of_nonneg_left (C.growth_ge b) sn
  linarith only [e, t, hb]

theorem max_z [Fintype ι] (dim : 2 ≤ ℓ) :
    ∃ j, C.h j < ℓ ∧ ∀ b, C.h b < ℓ → C.y b - l ≤ C.y j - l := by
  let S := Finset.univ.filter (fun j => C.h j < ℓ)
  obtain ⟨i, hi⟩ := C.first
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image S (fun j => C.y j - l) hS
  exact ⟨j, (Finset.mem_filter.mp hj).2, fun b h => hm b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)⟩

end Cycle

end Transition.Prefix
