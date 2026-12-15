import TrBase

namespace Transition.Window

noncomputable section

def Sorted (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → j < n → x i ≤ x j

def join (m : ℕ) (b t : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < m then b i else t (i - m)

/-- The top list may have excess over the shifted list. -/
structure Step (k : ℕ) (x y : ℕ → ℝ) : Prop where
  ordered₁ : ∀ i j, i ≤ j → j < k → x i ≤ x j
  ordered₂ : ∀ i j, i ≤ j → j < k → y i ≤ y j
  interlace : ∀ i, i+1 < k → x (i+1) ≤ y i
  last : x (k-1) ≤ y (k-1)

/-- The bottom list changes by removing a rank h and appending a new maximum. -/
structure Replacement (m : ℕ) (x y : ℕ → ℝ) : Prop where
  ordered₁ : ∀ i j, i ≤ j → j < m → x i ≤ x j
  ordered₂ : ∀ i j, i ≤ j → j < m → y i ≤ y j
  last : x (m-1) ≤ y (m-1)
  change : ∃ h : ℕ, h < m ∧ (∀ i, i < h → y i = x i) ∧
    (∀ i, h ≤ i → i+1 < m → y i = x (i+1))

end
end Transition.Window
