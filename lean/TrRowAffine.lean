import TrRowFlowPeriod

/-!
# Exact equivalence with extrema on continuous affine paths

No placement of either extremum at a break point is assumed on the
continuous side. Along every leg the ratio lies between its endpoint
values. The final break in a period may be replaced by the initial one.
-/

namespace Transition

open Finset

noncomputable section

namespace Row.Flow

variable {n w t m k : ℕ} {a g L x : ℝ} (f : Flow n)

def excursions (m w : ℕ) : ℕ :=
  ((range w).filter (fun t => f.j t < m ∧ m ≤ f.j (t+1))).card

/-- Bounds on the entire real ray and attainment in one closed period. -/
def Extrema (m k w : ℕ) (a g : ℝ) : Prop :=
  (∀ x, f.time 0 ≤ x → a ≤ f.ratio m k x ∧ f.ratio m k x ≤ a*g) ∧
  (∃ x, f.time 0 ≤ x ∧ x ≤ f.time w ∧ f.ratio m k x = a) ∧
  (∃ x, f.time 0 ≤ x ∧ x ≤ f.time w ∧ f.ratio m k x = a*g)

theorem count (m w : ℕ) : f.nodes.excursions m 0 w = f.excursions m w := by
  rw [f.nodes.excursions_card]
  simp only [excursions, nodes, Nat.zero_add]

theorem band_iff (hm : 0 < m) (hd : m+k ≤ n) :
    f.nodes.Band m k a g ↔ ∀ x, f.time 0 ≤ x → a ≤ f.ratio m k x ∧ f.ratio m k x ≤ a*g := by
  have node : ∀ t,
      (a * f.nodes.M t m ≤ f.nodes.U t m k ∧ f.nodes.U t m k ≤ a*g*f.nodes.M t m) ↔
      a ≤ f.ratio m k (f.time t) ∧ f.ratio m k (f.time t) ≤ a*g := by
    intro t
    have hp := f.M_pos hm (by omega) (f.increasing.monotone (Nat.zero_le t))
    rw [f.node_M] at hp
    rw [f.node_ratio, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · intro hb x hx
    obtain ⟨t, ht, ht'⟩ := f.cover hx
    have h₁ := (node t).mp (hb _)
    have h₂ := (node (t+1)).mp (hb _)
    rcases f.leg_ratio hm hd ht ht'.le with h|h
    · exact ⟨h₁.1.trans h.1, h.2.trans h₂.2⟩
    exact ⟨h₂.1.trans h.1, h.2.trans h₁.2⟩
  intro hb t
  exact (node t).mpr (hb _ (f.increasing.monotone (Nat.zero_le t)))

variable {f}

theorem Period.seam_ratio (p : f.Period w L) (hd : m+k ≤ n) :
    f.ratio m k (f.time w) = f.ratio m k (f.time 0) := by
  have h₁ := p.sample.M_scale 0 (show m ≤ n by omega)
  have h₂ := p.sample.U_scale 0 hd
  rw [Nat.zero_add] at h₁ h₂
  rw [f.node_ratio, f.node_ratio, h₁, h₂, mul_div_mul_left _ _ (lt_trans zero_lt_one p.dilation).ne']

theorem Period.bracket (p : f.Period w L) (hm : 0 < m) (hd : m+k ≤ n)
    (hx : f.time 0 ≤ x) (hx' : x ≤ f.time w) :
    ∃ i j, i < w ∧ j < w ∧
      f.ratio m k (f.time i) ≤ f.ratio m k x ∧ f.ratio m k x ≤ f.ratio m k (f.time j) := by
  have hw := p.length
  rcases hx'.eq_or_lt with he|hlt
  · rw [he, p.seam_ratio hd]
    exact ⟨0, 0, hw, hw, le_rfl, le_rfl⟩
  obtain ⟨t, ht, ht'⟩ := f.cover hx
  have htw : t < w := lt_of_not_ge fun h =>
    (not_lt_of_ge ((f.increasing.monotone h).trans ht)) hlt
  have next : ∃ j, j < w ∧ f.ratio m k (f.time (t+1)) = f.ratio m k (f.time j) := by
    by_cases h : t+1 < w
    · exact ⟨t+1, h, rfl⟩
    exact ⟨0, hw, by rw [show t+1 = w by omega, p.seam_ratio hd]⟩
  obtain ⟨j, hj, he⟩ := next
  have leg := f.leg_ratio hm hd ht ht'.le
  rw [he] at leg
  exact leg.elim (fun h => ⟨t, j, htw, hj, h⟩) (fun h => ⟨j, t, hj, htw, h⟩)

theorem Period.extrema_iff (p : f.Period w L) (hm : 0 < m) (hd : m+k ≤ n) :
    f.Extrema m k w a g ↔
      f.nodes.Band m k a g ∧
      (∃ i, i < w ∧ f.nodes.U i m k = a * f.nodes.M i m) ∧
      (∃ i, i < w ∧ f.nodes.U i m k = a*g * f.nodes.M i m) := by
  have eq : ∀ i c, f.nodes.U i m k = c * f.nodes.M i m ↔
      f.ratio m k (f.time i) = c := by
    intro i c
    have hp := f.M_pos hm (by omega) (f.increasing.monotone (Nat.zero_le i))
    rw [f.node_M] at hp
    rw [f.node_ratio, div_eq_iff hp.ne']
  rw [f.band_iff hm hd]
  constructor
  · rintro ⟨h, ⟨x, hx, hx', he⟩, ⟨y, hy, hy', he'⟩⟩
    obtain ⟨i, _, hi, _, hlo, _⟩ := p.bracket hm hd hx hx'
    obtain ⟨_, j, _, hj, _, hhi⟩ := p.bracket hm hd hy hy'
    rw [he] at hlo
    rw [he'] at hhi
    exact ⟨h, ⟨i, hi, (eq _ _).mpr (le_antisymm hlo
      (h _ (f.increasing.monotone (Nat.zero_le i))).1)⟩,
      ⟨j, hj, (eq _ _).mpr (le_antisymm (h _ (f.increasing.monotone (Nat.zero_le j))).2 hhi)⟩⟩
  rintro ⟨h, ⟨i, hi, he⟩, ⟨j, hj, he'⟩⟩
  exact ⟨h, ⟨f.time i, f.increasing.monotone (Nat.zero_le _), (f.increasing hi).le,
    (eq _ _).mp he⟩, ⟨f.time j, f.increasing.monotone (Nat.zero_le _), (f.increasing hj).le,
    (eq _ _).mp he'⟩⟩

end Row.Flow

/-- The moving coordinate indices and all sampled rows are recovered exactly. -/
theorem Row.Path.Period.resample {n w : ℕ} {L : ℝ} {q : Row.Path n} (p : q.Period w L) :
    p.flow.nodes = q := by
  have h : p.flow.nodes.X = q.X := funext fun t => funext (q.vertex t)
  have h' : p.flow.nodes.j = q.j := rfl
  generalize p.flow.nodes = z at h h' ⊢
  cases z
  cases q
  simp only at h h'
  subst_vars
  rfl

def AffineRealized (ℓ r : ℕ) (a g L : ℝ) (c : ℕ) : Prop :=
  0 < a ∧ ∃ (f : Row.Flow (ℓ+1+(r+2))) (w : ℕ),
    f.Period w L ∧ f.excursions (ℓ+1) w = c ∧ f.Extrema (ℓ+1) (r+2) w a g

def AffineSpectrum (ℓ r : ℕ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A g L c, AffineRealized ℓ r A g L c ∧ |A-a| < ε ∧ |A*g-b| < ε

variable {ℓ r c : ℕ} {a b g L : ℝ}

theorem realized_iff_affine : Realized ℓ r a g L c ↔ AffineRealized ℓ r a g L c := by
  constructor
  · rintro ⟨ha, q, w, p, hb, hc, h₁, h₂⟩
    refine ⟨ha, p.flow, w, p.continuous_period, ?_, ?_⟩
    · rwa [← p.flow.count, p.resample]
    · rw [p.continuous_period.extrema_iff (by omega) le_rfl, p.resample]
      exact ⟨hb, h₁, h₂⟩
  rintro ⟨ha, f, w, p, hc, he⟩
  obtain ⟨hb, h₁, h₂⟩ := (p.extrema_iff (by omega) le_rfl).mp he
  exact ⟨ha, f.nodes, w, p.sample, hb, (f.count _ _).trans hc, h₁, h₂⟩

theorem spectrum_iff_affine : Spectrum ℓ r a b ↔ AffineSpectrum ℓ r a b := by
  simp only [Spectrum, AffineSpectrum, realized_iff_affine]

end
end Transition
