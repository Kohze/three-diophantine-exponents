import TrRowAffine
import TrWindowBoundary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Transition.Arithmetic
noncomputable section

variable {k n ℓ r : ℕ} {a b g ρ : ℝ}

abbrev BasisData (k n : ℕ) := Fin k → Fin n → ℤ

def combine (B : BasisData k n) (c : Fin k → ℝ) (i : Fin n) : ℝ :=
  ∑ j, c j * (B j i : ℝ)

def gram (B : BasisData k n) : ℝ :=
  (Matrix.of fun j j' : Fin k => ∑ i, (B j i : ℝ) * (B j' i : ℝ)).det

def full (B : BasisData k n) : Prop :=
  0 < gram B ∧ ∀ z : Fin n → ℤ, (∃ c, ∀ i, (z i : ℝ) = combine B c i) →
    ∃ d : Fin k → ℤ, ∀ i, z i = ∑ j, d j * B j i

def distance (u : Fin n → ℝ) (B : BasisData k n) :=
  sInf (Set.range fun c => Real.sqrt (∑ i, (u i - combine B c i)^2))

def valid (u : Fin n → ℝ) : Prop :=
  (∑ i, (u i)^2) = 1 ∧ ∀ z : Fin n → ℤ, (∑ i, (z i : ℝ)*u i) = 0 → ∀ i, z i = 0

def soluble (k : ℕ) (u : Fin n → ℝ) (w X : ℝ) : Prop :=
  ∃ B : BasisData k n, full B ∧ Real.sqrt (gram B) ≤ X ∧
    Real.sqrt (gram B) * distance u B ≤ X^(-w)

def pair (k n : ℕ) (a b : ℝ) : Prop :=
  ∃ u : Fin n → ℝ, valid u ∧
    IsLUB {w : ℝ | ∃ Y : ℝ, 1 ≤ Y ∧ ∀ X, Y ≤ X → soluble k u w X} a ∧
    IsLUB {w : ℝ | ∀ Y : ℝ, 1 ≤ Y → ∃ X, Y ≤ X ∧ soluble k u w X} b

/-- External mathematical input, explicitly supplied by the caller. -/
def correspondence (ℓ r : ℕ) : Prop :=
  ∀ a b, pair (r+2) (r+2+(ℓ+1)) a b ↔ AffineSpectrum ℓ r a b

theorem model (H : correspondence ℓ r) :
    pair (r+2) (r+2+(ℓ+1)) a b ↔ Spectrum ℓ r a b :=
  (H a b).trans spectrum_iff_affine.symm

def boundary (ℓ r : ℕ) (a b : ℝ) : Prop :=
  IsLeast {y : ℝ | pair (r+2) (r+2+(ℓ+1)) a y} b

theorem transfer (H : correspondence ℓ r) (E : envelope ℓ r a b) :
    boundary ℓ r a b :=
  ⟨(model H).mpr E.1, fun _ hy => E.2 ((model H).mp hy)⟩

theorem right (H : correspondence ℓ r) (idx : admissibleIndex ℓ r) (hg : 2 ≤ g) :
    boundary ℓ r (rightArc r g) (rightArc r g * g) :=
  transfer H (right_boundary idx hg).1

theorem left (H : correspondence ℓ r) (idx : admissibleIndex ℓ r) (h : Ready r 2 ρ) :
    boundary ℓ r (leftArc ℓ r ρ) (leftArc ℓ r ρ * ratio ℓ ρ) :=
  transfer H (left_boundary idx h).1

open Finset

theorem floor_period {L : ℝ} {c : ℕ} (p : Realized ℓ r a g L c) :
    ((r:ℝ)+2) / ((ℓ:ℝ)+1) ≤ a := by
  obtain ⟨_,q,_,_,_,_,⟨t,_,he⟩,_⟩ := p
  let x := q.X t (ℓ+1)
  have h₁ : q.M t (ℓ+1) ≤ ((ℓ:ℝ)+1) * x := by
    calc
      _ ≤ ∑ _i ∈ range (ℓ+1), x :=
        sum_le_sum fun i hi => q.ordered t (0+i) (ℓ+1) (by have := mem_range.mp hi; omega) (by omega)
      _ = _ := by simp
  have h₂ : ((r:ℝ)+2) * x ≤ q.U t (ℓ+1) (r+2) := by
    calc
      _ = ∑ _i ∈ range (r+2), x := by simp
      _ ≤ _ := sum_le_sum fun i hi =>
        q.ordered t (ℓ+1) (ℓ+1+i) (by omega) (by have := mem_range.mp hi; omega)
  apply (div_le_iff₀ (by positivity : 0 < (ℓ:ℝ)+1)).mpr
  apply le_of_mul_le_mul_right _ (q.M_pos t (show ℓ < ℓ+1+(r+2) by omega))
  calc
    _ ≤ ((r:ℝ)+2) * (((ℓ:ℝ)+1) * x) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = ((r:ℝ)+2) * x * ((ℓ:ℝ)+1) := by ring
    _ ≤ q.U t (ℓ+1) (r+2) * ((ℓ:ℝ)+1) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [he]; ring

theorem floor_spectrum (p : Spectrum ℓ r a b) : ((r:ℝ)+2) / ((ℓ:ℝ)+1) ≤ a := by
  by_contra! h
  obtain ⟨A,t,L,c,w,ha,_⟩ := p _ (sub_pos.mpr h)
  linarith only [floor_period w,(abs_lt.mp ha).2]

theorem bound (H : correspondence ℓ r) (hl : 0 < ℓ) 
    (p : pair (r+2) (r+2+(ℓ+1)) a b) : 1 ≤ b/a ∧ a ≤ rightArc r (b/a) :=
  global_inequality hl (lt_of_lt_of_le (by positivity) (floor_spectrum ((model H).mp p)))
    ((model H).mp p)

open Window.Corner

def F (ℓ r : ℕ) (a : ℝ) : ℝ :=
  sInf {y | pair (r+2) (r+2+(ℓ+1)) a y}

theorem corner (H : correspondence ℓ r) (idx : admissibleIndex ℓ r) :
    ¬ DifferentiableAt ℝ (F ℓ r) (seam r) := by
  have E : F ℓ r = Window.Corner.boundary ℓ r := by
    funext x
    unfold F Window.Corner.boundary
    congr 1
    ext y
    exact model H
  rw [E]
  exact (boundary_corner idx).2.2.2

end
end Transition.Arithmetic
