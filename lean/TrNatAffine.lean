import TrNatBase
import TrRowAffine

/-!
# Natural triples on continuous affine paths

Time divided by the shorter prefix equals one plus the top-to-bottom
ratio at the adjacent cut. Thus the same endpoint comparison applies to
all three extrema. We use the whole first closed period for attainment,
even when the sampled witness was given arbitrarily far along the ray.
-/

namespace Transition.Natural

open Transition.Row Finset

noncomputable section

def AffinePeak {n : ℕ} (f : Flow n) (ℓ w : ℕ) (W : ℝ) : Prop :=
  (∀ x, f.time 0 ≤ x → x / f.M ℓ x ≤ W) ∧
  ∃ x, f.time 0 ≤ x ∧ x ≤ f.time w ∧ x / f.M ℓ x = W

def AffineRealized (ℓ r : ℕ) (a g W : ℝ) : Prop :=
  0 < a ∧ ∃ (f : Flow (ℓ+1+(r+2))) (w : ℕ) (L : ℝ),
    f.Period w L ∧ f.Extrema (ℓ+1) (r+2) w a g ∧ AffinePeak f ℓ w W

def AffineSpectrum (ℓ r : ℕ) (a b W : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A g w, AffineRealized ℓ r A g w ∧
    |A-a| < ε ∧ |A*g-b| < ε ∧ |w-W| < ε

variable {n ℓ r w m k : ℕ} {a b g W L x : ℝ}

namespace Affine

theorem sum_time {f : Flow n} (hd : m+k = n) (hx : f.time 0 ≤ x) :
    f.M m x + f.T m k x = x := by
  unfold Flow.M Flow.T
  rw [← sum_range_add, hd]
  exact f.clock x hx

theorem repeat_ratio {f : Flow n} (p : f.Period w L) (hd : m+k ≤ n) (t : ℕ) :
    ∃ i, i < w ∧ f.ratio m k (f.time i) = f.ratio m k (f.time t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < w
    · exact ⟨t,h,rfl⟩
    have hw := p.length
    obtain ⟨u,rfl⟩ : ∃ u, t = u+w := ⟨t-w, by omega⟩
    obtain ⟨i,hi,he⟩ := ih u (by omega)
    refine ⟨i,hi,?_⟩
    rw [he, f.node_ratio, f.node_ratio, p.sample.M_scale _ (show m ≤ n by omega),
      p.sample.U_scale _ hd, mul_div_mul_left _ _ (zero_lt_one.trans p.dilation).ne']

theorem sampled_extreme {f : Flow n} (p : f.Period w L) (hm : 0 < m) (hd : m+k ≤ n)
    {z : ℝ} (h : ∃ i, f.nodes.U i m k = z * f.nodes.M i m) :
    ∃ i, i < w ∧ f.nodes.U i m k = z * f.nodes.M i m := by
  have eq : ∀ i, f.ratio m k (f.time i) = z ↔ f.nodes.U i m k = z * f.nodes.M i m := by
    intro i
    have hp := f.M_pos hm (by omega) (f.increasing.monotone (Nat.zero_le i))
    rw [f.node_M] at hp
    rw [f.node_ratio, div_eq_iff hp.ne']
  obtain ⟨t,ht⟩ := h
  obtain ⟨i,hi,he⟩ := repeat_ratio p hd t
  exact ⟨i,hi,(eq i).mp (he.trans ((eq t).mpr ht))⟩

variable {f : Flow (ℓ+1+(r+2))}

theorem adjacent (hl : 0 < ℓ) (hx : f.time 0 ≤ x) :
    x / f.M ℓ x = 1 + f.ratio ℓ (r+3) x := by
  have hp := f.M_pos hl (by omega) hx
  have hs := sum_time (m:=ℓ) (k:=r+3) (by omega) hx
  calc
    _ = (f.M ℓ x + f.T ℓ (r+3) x) / f.M ℓ x := by rw [hs]
    _ = _ := by rw [add_div, div_self hp.ne', Flow.ratio]

theorem vertex (t : ℕ) :
    f.time t / f.M ℓ (f.time t) =
      (f.nodes.M t (ℓ+1) + f.nodes.U t (ℓ+1) (r+2)) / f.nodes.M t ℓ := by
  have h := f.increasing.monotone (Nat.zero_le t)
  rw [← f.node_M, ← f.node_T, ← f.node_M, sum_time rfl h]

theorem peak_iff (hl : 0 < ℓ) (p : f.Period w L) :
    peak f.nodes ℓ r W ↔ AffinePeak f ℓ w W := by
  have hd : ℓ+(r+3) ≤ ℓ+1+(r+2) := by omega
  have hp : ∀ t, 0 < f.nodes.M t ℓ := by
    intro t
    rw [← f.node_M]
    exact f.M_pos hl (by omega) (f.increasing.monotone (Nat.zero_le _))
  constructor
  · rintro ⟨upper,t,hit⟩
    have bound : ∀ i, 1 + f.ratio ℓ (r+3) (f.time i) ≤ W := by
      intro i
      rw [← adjacent hl (f.increasing.monotone (Nat.zero_le _)), vertex, div_le_iff₀ (hp i)]
      exact upper i
    constructor
    · intro x hx
      obtain ⟨i,hi,hi'⟩ := f.cover hx
      rw [adjacent hl hx]
      rcases f.leg_ratio hl hd hi hi'.le with h|h
      · exact (add_le_add_right h.2 1).trans (bound _)
      exact (add_le_add_right h.2 1).trans (bound _)
    obtain ⟨i,hi,he⟩ := repeat_ratio p hd t
    refine ⟨f.time i, f.increasing.monotone (Nat.zero_le _), (f.increasing hi).le, ?_⟩
    rw [adjacent hl (f.increasing.monotone (Nat.zero_le _)), he,
      ← adjacent hl (f.increasing.monotone (Nat.zero_le _)), vertex, div_eq_iff (hp t).ne']
    exact hit
  rintro ⟨upper,x,hx,hx',hit⟩
  have bound : ∀ i, f.nodes.M i (ℓ+1) + f.nodes.U i (ℓ+1) (r+2) ≤ W*f.nodes.M i ℓ := by
    intro i
    have h := upper _ (f.increasing.monotone (Nat.zero_le i))
    rwa [vertex, div_le_iff₀ (hp i)] at h
  obtain ⟨_,j,_,_,_,hj⟩ := p.bracket hl hd hx hx'
  have he : W ≤ f.time j / f.M ℓ (f.time j) := by
    rw [← hit, adjacent hl hx, adjacent hl (f.increasing.monotone (Nat.zero_le _))]
    exact add_le_add_right hj 1
  rw [vertex, le_div_iff₀ (hp j)] at he
  exact ⟨bound,j,le_antisymm (bound j) he⟩

end Affine

theorem realized_iff_affine (hl : 0 < ℓ) :
    realized ℓ r a g W ↔ AffineRealized ℓ r a g W := by
  constructor
  · rintro ⟨ha,q,w,L,p,hb,h₁,h₂,hp⟩
    have per := p.continuous_period
    refine ⟨ha,p.flow,w,L,per,?_,?_⟩
    · rw [per.extrema_iff (by omega) le_rfl]
      refine ⟨by rwa [p.resample], ?_, ?_⟩
      · apply Affine.sampled_extreme per (by omega) le_rfl
        rwa [p.resample]
      · apply Affine.sampled_extreme per (by omega) le_rfl
        rwa [p.resample]
    · exact (Affine.peak_iff hl per).mp (by rwa [p.resample])
  rintro ⟨ha,f,w,L,p,he,hp⟩
  obtain ⟨hb,⟨i,_,h₁⟩,⟨j,_,h₂⟩⟩ := (p.extrema_iff (by omega) le_rfl).mp he
  exact ⟨ha,f.nodes,w,L,p.sample,hb,⟨i,h₁⟩,⟨j,h₂⟩,(Affine.peak_iff hl p).mpr hp⟩

theorem spectrum_iff_affine (hl : 0 < ℓ) :
    spectrum ℓ r a b W ↔ AffineSpectrum ℓ r a b W := by
  simp only [spectrum, AffineSpectrum, realized_iff_affine hl]

end
end Transition.Natural
