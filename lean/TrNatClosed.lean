import TrNatBand
import TrNatClosure

/-!
# Positive-index bands persist under closure

The first lower endpoint survives by a direct approximation argument.
Locate the first positive-index upper endpoint not below the limiting
value. Its predecessor, if present, supplies the lower bound. This works
even far out in the tail where adjacent bands may overlap.
-/

namespace Transition.Natural

variable {ℓ r : ℕ} {G W : ℝ}

private theorem first_lower (hl : 0 < ℓ) (large : 64 ≤ G)
    (mem : spectrum ℓ r (base r G) (base r G*G) W) :
    low (base r G) G 1 ≤ W := by
  have hg : 0 < G := by linarith
  have ha : 0 < base r G := by linarith only [hg, base_height r large]
  by_contra! h
  obtain ⟨u,hu,open_set⟩ := Metric.eventually_nhds_iff.mp (near_open r large)
  let x := low (base r G) G 1
  have hp : 0 < min u (x-W) := lt_min hu (sub_pos.mpr h)
  obtain ⟨a,g,w,z,h₁,h₂,h₃⟩ := mem _ hp
  have near := open_set (y := (a,a*g)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _)))
  change Near r a (a*g/a) (base r G) G at near
  rw [mul_comm a, mul_div_cancel_right₀ _ z.1.ne'] at near
  obtain ⟨s,hs,lo,_⟩ := bands_pos hl near z
  have hx : x ≤ low (base r G) G s := by
    unfold x low
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hs) (by positivity)
  have hh : w-W < x-W := (abs_lt.mp h₃).2.trans_le (min_le_right _ _)
  linarith only [hh,hx,lo]

theorem bands_closed (hl : 0 < ℓ) (large : 64 ≤ G)
    (mem : spectrum ℓ r (base r G) (base r G*G) W) :
    ∃ s : ℕ, 0 < s ∧ low (base r G) G s ≤ W ∧ W ≤ high (base r G) G s := by
  have hg : 0 < G := by linarith
  have ha : 0 < base r G := by linarith only [hg, base_height r large]
  have hex : ∃ s : ℕ, 0 < s ∧ W ≤ high (base r G) G s := by
    have h : 1 < G+8 := by linarith
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (W/(64*base r G*G)) h
    have hp : 0 < 64*base r G*G := by positivity
    refine ⟨s+1, Nat.succ_pos _, ?_⟩
    unfold high
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hs.le.trans (pow_le_pow_right₀ h.le (Nat.le_succ s)))
  obtain ⟨hs,hi⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hs, ?_, hi⟩
  by_cases h : Nat.find hex = 1
  · rw [h]
    exact first_lower hl large mem
  have prev : ¬ W ≤ high (base r G) G (Nat.find hex - 1) :=
    fun hx => Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨by omega, hx⟩
  have necessary : Necessary ℓ r := fun near z => bands hl near z
  have lo := (below_or_above necessary large mem (Nat.find hex-1)).resolve_left prev
  rwa [Nat.sub_add_cancel hs] at lo

end Transition.Natural
