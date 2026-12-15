import TrFinite
import TrRowWitness
import Mathlib.Topology.Order.IntermediateValue

/-! The three main statements at the level of proper periodic paths
and their closure. No Diophantine correspondence is assumed here. -/

namespace Transition
open Row.Path Window Filter Topology
noncomputable section

variable {ℓ r c : ℕ} {a b g g' ρ L G : ℝ}

theorem construction_all (idx : admissibleIndex ℓ r) : Supply ℓ r := by
  intro G x y big lo hi
  obtain ⟨N,M,B,T,least,rows⟩ :=
    period_rows big idx.1 idx.2 (R:=remMass ℓ x) (l:=leastMass ℓ x) rfl rfl lo hi
  obtain ⟨q,w,per,band,ct,first,last⟩ := rows.period
  exact ⟨N,least,rows.a_pos,q,w,per,band,ct,⟨0,per.length,first⟩,last⟩

/-- On the unbounded arc the boundary is reached only in the closure. -/
theorem right_boundary (idx : admissibleIndex ℓ r) (hg : 2 ≤ g) :
    envelope ℓ r (rightArc r g) (rightArc r g*g) ∧
    ∀ L c, ¬Realized ℓ r (rightArc r g) g L c :=
  high_solution idx hg (construction_all idx)

/-- Immediately below the transition the boundary has a minimizing period.
The two simultaneous minima are ρ and the least c such that g^c ≥ ρ. -/
theorem left_boundary (idx : admissibleIndex ℓ r) (ready : Ready r 2 ρ) :
    envelope ℓ r (leftArc ℓ r ρ) (leftArc ℓ r ρ * ratio ℓ ρ) ∧
    ∃ c, LeastPower ρ (ratio ℓ ρ) c ∧ Realized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) ρ c ∧
      ∀ L d, Realized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) L d →
        ρ ≤ L ∧ c ≤ d ∧ (1 < ℓ → ∃ j : ℕ, 0 < j ∧ L = ρ^j) :=
  left_solution idx ready (construction_all idx)

/-- The upper bound and attainment for each cap, uniform on bounded quotient ranges. -/
theorem capped_optimum (idx : admissibleIndex ℓ r) (ready : Ready r G ρ)
    (lo : ratio ℓ ρ ≤ g) (hi : g ≤ G) :
    ∃ c, LeastPower ρ g c ∧ Realized ℓ r (restricted ℓ r g ρ) g ρ c ∧
      ∀ a L d, Realized ℓ r a g L d → L ≤ ρ →
        a ≤ restricted ℓ r g ρ ∧ (a=restricted ℓ r g ρ → L=ρ ∧ c≤d) :=
  finite_penalty idx ready lo hi (construction_all idx)

/-- Every quotient just below two occurs in the left parametrization. -/
theorem interval (idx : admissibleIndex ℓ r) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : ℝ, 2-η < g → g < 2 →
       ∃ ρ : ℝ, Ready r 2 ρ ∧ ratio ℓ ρ = g ∧
           envelope ℓ r (leftArc ℓ r ρ) (leftArc ℓ r ρ * g) := by
  obtain ⟨B,hB⟩ := ready_eventually r 2
  have hb := (cutoff_spec (hB B le_rfl).1).1
  refine ⟨2-ratio ℓ B, sub_pos.mpr (ratio_bounds idx.1 hb.le).2, ?_⟩
  intro y hlo hy
  let x := max B (2/(2-y))
  have hbx : B ≤ x := le_max_left _ _
  have hx : 0 < x := by linarith
  have hq : 2/x ≤ 2-y := (div_le_iff₀ hx).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hy)).mp (le_max_right B (2/(2-y))))
  obtain ⟨_,hr,_,hl,_⟩ := masses idx.1 hx
  have hs : y ≤ ratio ℓ x := by
    unfold ratio
    linarith [show 2/x = 2*(1/x) by ring]
  have ct : ContinuousOn (ratio ℓ) (Set.Icc B x) := fun z hz =>
    (ratio_cont ℓ (by linarith [hz.1] : 0 < z)).continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hbx ct
    (show y ∈ Set.Icc (ratio ℓ B) (ratio ℓ x) from ⟨by linarith,hs⟩)
  exact ⟨z,hB z hz.1,he,by rw [← he]; exact (left_boundary idx (hB z hz.1)).1⟩

/-- The arithmetic index is the top group size r+2. At a finite point
the quotient of ordinary to uniform is b/a. -/
theorem global_inequality (hl : 0 < ℓ) (ha : 0 < a) (mem : Spectrum ℓ r a b) :
    1 ≤ b/a ∧ a ≤ rightArc r (b/a) := by
  have hab : a ≤ b := by
    by_contra! h
    obtain ⟨A,t,L',d,w,aa,bb⟩ := mem ((a-b)/2) (by linarith)
    linarith only [(abs_lt.mp aa).1, (abs_lt.mp bb).2,
      le_mul_of_one_le_right w.1.le w.quotient]
  have hg := (one_le_div ha).mpr hab
  refine ⟨hg, ?_⟩
  by_contra! bad
  have ct : Continuous (rightArc r) := (geo_cont r).add (continuous_id.mul (continuous_id.pow r))
  have good : ∀ᶠ z in 𝓝[>] (b/a), rightArc r z < a :=
    (ct.continuousWithinAt : ContinuousWithinAt (rightArc r) (Set.Ioi (b/a)) (b/a)).eventually (gt_mem_nhds bad)
  have rg : ∀ᶠ z in 𝓝[>] (b/a), b/a < z := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (rg.and good).exists
  have hp := zero_lt_one.trans_le hg
  have bound : a ≤ rightArc r t := by
    apply exclude_ray mem (hp.trans ht) (by rw [mul_comm]; exact (div_lt_iff₀ ha).mp ht)
    intro A y L' d w hy
    refine (w.height hl).trans ?_
    rcases eq_or_lt_of_le hy with he | hy'
    · exact he ▸ le_rfl
    exact (right_strict r (zero_lt_one.trans_le w.quotient) hy').le
  exact ht'.not_ge bound

end
end Transition
