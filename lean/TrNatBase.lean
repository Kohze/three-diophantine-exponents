import TrMain
namespace Transition.Natural
open Row
noncomputable section

def base (r : ℕ) (G : ℝ) : ℝ := cap G (G-2) r

def low (A G : ℝ) (s : ℕ) : ℝ := A*G/64 * (G-8)^s
def high (A G : ℝ) (s : ℕ) : ℝ := 64*A*G * (G+8)^s

def peak {n : ℕ} (q : Row.Path n) (ℓ r : ℕ) (W : ℝ) : Prop :=
  (∀ t, q.M t (ℓ+1) + q.U t (ℓ+1) (r+2) ≤ W * q.M t ℓ) ∧
   ∃ t, q.M t (ℓ+1) + q.U t (ℓ+1) (r+2) = W * q.M t ℓ

def realized (ℓ r : ℕ) (a g W : ℝ) : Prop :=
  0 < a ∧ ∃ (q : Row.Path (ℓ+1+(r+2))) (w : ℕ) (L : ℝ),
    q.Period w L ∧ q.Band (ℓ+1) (r+2) a g ∧
    (∃ i, q.U i (ℓ+1) (r+2) = a * q.M i (ℓ+1)) ∧
    (∃ i, q.U i (ℓ+1) (r+2) = a*g * q.M i (ℓ+1)) ∧ peak q ℓ r W

def spectrum (ℓ r : ℕ) (a b W : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A g w, realized ℓ r A g w ∧
    |A-a| < ε ∧ |A*g-b| < ε ∧ |w-W| < ε

structure Near (r : ℕ) (a g A G : ℝ) : Prop where
  large : 64 ≤ G
  height : G/2 ≤ A
  lo : A/2 ≤ a
  hi : a ≤ 2*A
  ratioLo : G-1 ≤ g
  ratioHi : g ≤ G+1
  bound : cap g (g-3) r ≤ a
end
end Transition.Natural
