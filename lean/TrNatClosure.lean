import TrNatBase
import TrFlexNonsemi

namespace Transition.Natural
open Filter Topology
noncomputable section

variable {ℓ r : ℕ} {a b G A W : ℝ}

def Necessary (ℓ r : ℕ) : Prop :=
  ∀ {a g A G W : ℝ}, Near r a g A G → realized ℓ r a g W →
    ∃ s : ℕ, low A G s ≤ W ∧ W ≤ high A G s

def Supply (ℓ r : ℕ) : Prop :=
  ∀ {G : ℝ}, 64 ≤ G → ∀ s : ℕ, 2*(r+2)+1 ≤ s →
    ∃ W, realized ℓ r (base r G) G W ∧
      base r G * G^s ≤ W ∧ W ≤ 4 * base r G * G^(2*s)

theorem base_height (r : ℕ) (large : 64 ≤ G) : G/2 ≤ base r G := by
  have h := (cap_mono (by linarith : 1 ≤ G) (by linarith : 0 ≤ G-2)).monotone
    (show 0 ≤ r by omega)
  rw [cap_zero] at h
  unfold base
  linarith

theorem near_open (r : ℕ) (large : 64 ≤ G) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (base r G,base r G*G),
      Near r p.1 (p.2/p.1) (base r G) G := by
  have h := base_height r large
  have pos : 0 < base r G := by linarith
  let z : ℝ × ℝ := (base r G, base r G * G)
  let t (p : ℝ × ℝ) := p.2/p.1
  have eq : t z = G := by
    change base r G * G / base r G = G
    rw [mul_comm,mul_div_cancel_right₀ _ pos.ne']
  have c : ContinuousAt t z := continuousAt_snd.div continuousAt_fst pos.ne'
  have d : ContinuousAt (fun p => cap (t p) (t p-3) r) z :=
    ((geo_cont r).continuousAt.comp c).add ((c.sub continuousAt_const).mul (c.pow r))
  have hlt : cap (t z) (t z-3) r < z.1 := by
    rw [eq]
    change cap G (G-3) r < base r G
    unfold base cap
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith : G-3<G-2) (pow_pos (by linarith) r)) _
  have f : ContinuousAt (@Prod.fst ℝ ℝ) z := continuousAt_fst
  filter_upwards [f.eventually (lt_mem_nhds (show base r G/2 < z.1 from by
    change base r G/2 < base r G; linarith)),
    f.eventually (gt_mem_nhds (show z.1 < 2 * base r G from by
      change base r G < 2 * base r G; linarith)),
    c.eventually (lt_mem_nhds (show G-1 < t z by rw [eq]; linarith)),
    c.eventually (gt_mem_nhds (show t z < G+1 by rw [eq]; linarith)),
    d.eventually_lt f hlt] with p p1 p2 p3 p4 p5
  exact ⟨large,h,le_of_lt p1, le_of_lt p2, le_of_lt p3, le_of_lt p4, p5.le⟩

theorem below_or_above (necessary : Necessary ℓ r) (large : 64 ≤ G)
    (mem : spectrum ℓ r (base r G) (base r G*G) W) (j : ℕ) :
    W ≤ high (base r G) G j ∨ low (base r G) G (j+1) ≤ W := by
  have ha := base_height r large
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := Metric.eventually_nhds_iff.mp (near_open r large)
  let x := high (base r G) G j
  let y := low (base r G) G (j+1)
  let ε := min u (min (W-x) (y-W))
  have ep : 0 < ε := lt_min hu (lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  obtain ⟨a,g,w,z,h1,h2,h3⟩ := mem ε ep
  have e1 : ε ≤ u := min_le_left _ _
  have e2 : ε ≤ W-x := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ y-W := (min_le_right _ _).trans (min_le_right _ _)
  have ne := hu' (y:=(a,a*g)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (h1.trans_le e1) (h2.trans_le e1))
  change Near r a (a*g/a) (base r G) G at ne
  rw [mul_comm a, mul_div_cancel_right₀ _ z.1.ne'] at ne
  obtain ⟨s,lo,hi⟩ := necessary ne z
  have pa : 0 < base r G := by linarith
  have pg : 0 < G := by linarith
  rcases le_or_gt s j with sm | sm
  · have hh : high (base r G) G s ≤ x := by
      unfold x high
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) sm) (by positivity)
    linarith only [hi,hh,e2,(abs_lt.mp h3).1]
  · have hh : y ≤ low (base r G) G s := by
      unfold y low
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) sm) (by positivity)
    linarith only [lo,hh,e3,(abs_lt.mp h3).2]

end
end Transition.Natural
