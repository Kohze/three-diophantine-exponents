import TrInterlaceMoves
import TrWindowRows

/-!
# Legal walks for every row of the interpolating construction

The endpoint thresholds permit both the switch to the bottom group and the
return to the top, even when the first or the last proposed motion is null.
-/

namespace Transition.Window

variable {e k r : ℕ} {u v x y : ℕ → ℝ}

theorem frame_sorted (bu : Sorted (e+1) u) (tx : Sorted k x)
    (tie : u e ≤ x 0) : Sorted (e+1+k) (frame (e+1) k u x) := by
  intro i j hij hj
  by_cases h : j < e+1
  · rw [frame_bottom _ _ h, frame_bottom _ _ (by omega : i < e+1)]
    exact bu _ _ hij h
  rw [frame_top _ _ (by omega) hj]
  by_cases hi : i < e+1
  · rw [frame_bottom _ _ hi]
    exact (bu i e (by omega) (by omega)).trans
      (tie.trans (tx 0 _ (by omega) (by omega)))
  rw [frame_top _ _ (by omega) (by omega)]
  exact tx _ _ (by omega) (by omega)

theorem walk_pair (bottom : Replacement (e+1) u v) (top : Step (r+2) x y)
    (start : u e = x 0) (finish : v e = y 0) :
    Walk (e+1+(r+2)) (fun j => e+1 ≤ j)
      (frame (e+1) (r+2) u x) (u e) (frame (e+1) (r+2) u y) (u e) ∧
    Walk (e+1+(r+2)) (fun j => j < e+1)
      (frame (e+1) (r+2) u y) (u e) (frame (e+1) (r+2) v y) (v e) := by
  have last : u e ≤ v e := bottom.last
  have initial := frame_sorted bottom.ordered₁ top.ordered₁ start.le
  have middle := frame_sorted bottom.ordered₁ top.ordered₂ (last.trans finish.le)
  have final := frame_sorted bottom.ordered₂ top.ordered₂ finish.le
  constructor
  · have w : Walk (e+1+(r+2)) (fun j => e+1 ≤ j)
        (frame (e+1) (r+2) u x) (frame (e+1) (r+2) u x (e+1))
        (frame (e+1) (r+2) u y) (frame (e+1) (r+2) u y (e+1)) := by
      apply Walk.interlace (b := e+1+(r+1)) initial middle (by omega) (by omega)
        (fun _ h _ => h)
      · intro i hi
        rw [frame_bottom _ _ hi, frame_bottom _ _ hi]
      · intro i hi
        unfold frame
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · intro i hi hi'
        rw [frame_top _ _ (by omega) (by omega), frame_top _ _ hi (by omega),
          show i+1-(e+1) = i-(e+1)+1 by omega]
        exact top.interlace _ (by omega)
      · rw [frame_top _ _ (by omega) (by omega), frame_top _ _ (by omega) (by omega),
          Nat.add_sub_cancel_left]
        exact top.last
    rw [frame_top _ _ le_rfl (by omega), frame_top _ _ le_rfl (by omega),
      Nat.sub_self, ← start, ← finish] at w
    exact w.lower last
  · obtain ⟨h, hh, lo, shift⟩ := bottom.change
    have begin_le : frame (e+1) (r+2) u y h ≤ u e := by
      rw [frame_bottom _ _ hh]
      exact bottom.ordered₁ _ _ (by omega) (by omega)
    apply (Walk.nil (I := fun j => j < e+1) middle begin_le).append
    have endpoint : frame (e+1) (r+2) v y e = v e := frame_bottom _ _ (by omega)
    rw [← endpoint]
    apply Walk.upward middle final (by omega) (by omega) (fun _ _ h => Nat.lt_succ_of_le h)
    · intro i hi
      rw [frame_bottom _ _ (by omega), frame_bottom _ _ (by omega), lo i hi]
    · intro i hi
      unfold frame join
      simp only [ite_eq_right (by omega : ¬ i < e+1)]
    · intro i hi hi'
      rw [frame_bottom _ _ (by omega), frame_bottom _ _ (by omega)]
      exact shift _ hi (by omega)
    · rw [frame_bottom _ _ (by omega), endpoint]
      exact last

variable {N : ℕ} {g a ρ : ℝ} {M : ℕ → ℝ} {B T : ℕ → ℕ → ℝ}

theorem Rows.walks (rows : Rows N r e g a ρ M B T) : ∀ i, i < N →
    Walk (e+1+(r+2)) (fun j => e+1 ≤ j)
      (frame (e+1) (r+2) (B i) (T i)) (B i e)
      (frame (e+1) (r+2) (B i) (T (i+1))) (B i e) ∧
    Walk (e+1+(r+2)) (fun j => j < e+1)
      (frame (e+1) (r+2) (B i) (T (i+1))) (B i e)
      (frame (e+1) (r+2) (B (i+1)) (T (i+1))) (B (i+1) e) :=
  fun i hi => walk_pair (rows.bottom i hi) (rows.top i hi)
    (rows.tie i hi.le) (rows.tie (i+1) hi)

end Transition.Window
