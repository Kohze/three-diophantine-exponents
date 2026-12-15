import TrSpectrum

namespace Transition
open Row.Path Window Filter Topology
noncomputable section

/-- Scalar optimum at a fixed dilation bound. -/
def restricted (ℓ r : ℕ) (g ρ : ℝ) : ℝ :=
  value g (remMass ℓ ρ) (leastMass ℓ ρ) r

/-- Isolated for modularity. The final module supplies this property by construction. -/
def Supply (ℓ r : ℕ) : Prop :=
  ∀ (G ρ g : ℝ), Large r G ρ → ratio ℓ ρ ≤ g → g ≤ G →
   ∃ c, LeastPower ρ g c ∧ Realized ℓ r (restricted ℓ r g ρ) g ρ c

variable {ℓ r c : ℕ} {a b g g' x y ρ L G : ℝ}

theorem restricted_mono (r : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (loss_small : loss r (remMass ℓ ρ) (leastMass ℓ ρ) < 1) :
    restricted ℓ r x ρ < restricted ℓ r y ρ := by
  unfold restricted value cap
  have hp := zero_lt_one.trans_le hx
  exact add_lt_add_of_le_of_lt (geo_inc _ hp.le hxy.le)
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sub_lt_sub_right hxy _)
      (pow_le_pow_left₀ hp.le hxy.le r) (sub_nonneg.mpr (loss_small.le.trans hx))
      (pow_pos (hp.trans hxy) _))

theorem Realized.contact (w : Realized ℓ r a g L c) (idx : admissibleIndex ℓ r)
    (hc : cutoff r G < ρ) (lo : ratio ℓ ρ ≤ g) (hi : g ≤ G)
    (regime : g = ratio ℓ ρ ∨ L ≤ ρ) :
    a ≤ restricted ℓ r g ρ ∧ (a=restricted ℓ r g ρ →
      ρ ≤ L ∧ (1 < ℓ → ∃ d : ℕ, 0 < d ∧ L = ρ ^ d)) := by
  obtain ⟨_,q,_,per,band,_⟩ := w
  exact per.sharp idx.1 le_rfl idx.2 (cutoff_spec hc).2.2
    (R:=remMass ℓ ρ) (l:=leastMass ℓ ρ) rfl rfl lo hi regime band

theorem finite_penalty (idx : admissibleIndex ℓ r) (ready : Ready r G ρ)
    (lo : ratio ℓ ρ ≤ g) (hi : g ≤ G) (supply : Supply ℓ r) :
    ∃ c, LeastPower ρ g c ∧ Realized ℓ r (restricted ℓ r g ρ) g ρ c ∧
      ∀ a L d, Realized ℓ r a g L d → L ≤ ρ →
        a ≤ restricted ℓ r g ρ ∧ (a=restricted ℓ r g ρ → L=ρ ∧ c≤d) := by
  obtain ⟨c,hc,w⟩ := supply G ρ g ready.2 lo hi
  refine ⟨c,hc,w,?_⟩
  intro a L d z hd
  have ht := z.contact idx ready.1 lo hi (Or.inr hd)
  refine ⟨ht.1,fun e => ⟨le_antisymm hd (ht.2 e).1,?_⟩⟩
  by_contra! h
  exact (not_lt_of_ge ((ht.2 e).1.trans z.count)) (hc.2 d h)

theorem left_solution (idx : admissibleIndex ℓ r) (ready : Ready r 2 ρ)
    (supply : Supply ℓ r) :
    envelope ℓ r (leftArc ℓ r ρ) (leftArc ℓ r ρ * ratio ℓ ρ) ∧
    ∃ c, LeastPower ρ (ratio ℓ ρ) c ∧ Realized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) ρ c ∧
      ∀ L d, Realized ℓ r (leftArc ℓ r ρ) (ratio ℓ ρ) L d →
        ρ ≤ L ∧ c ≤ d ∧ (1 < ℓ → ∃ j : ℕ, 0 < j ∧ L = ρ^j) := by
  have hi := (ratio_bounds idx.1 (cutoff_spec ready.1).1.le).2.le
  obtain ⟨c,hc,w⟩ := supply 2 ρ (ratio ℓ ρ) ready.2 le_rfl hi
  refine ⟨⟨w.mem,fun _ hy => left_lower idx ready.1 hy⟩,c,hc,w,?_⟩
  intro L d z
  have ht := (z.contact idx ready.1 le_rfl hi (Or.inl rfl)).2 rfl
  refine ⟨ht.1,?_,ht.2⟩
  by_contra! h
  exact (not_lt_of_ge (ht.1.trans z.count)) (hc.2 d h)

theorem high_limit (idx : admissibleIndex ℓ r) (hg : 2 ≤ g) (supply : Supply ℓ r) :
    Spectrum ℓ r (rightArc r g) (rightArc r g * g) := by
  intro ε he
  obtain ⟨B,hB⟩ := large_eventually r g
  let ρ := max 16 (max B (((r:ℝ)+1)*g^r*g/ε + 1))
  have h16 : 16 ≤ ρ := le_max_left _ _
  have hx : 0 < ρ := by linarith
  have hl : B ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have he' : ((r:ℝ)+1)*g^r*g/ε + 1 ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  have hlo := (ratio_bounds idx.1 h16).2.le.trans hg
  obtain ⟨c,_,w⟩ := supply g ρ g (hB ρ hl) hlo le_rfl
  have hmain : rightArc r g - restricted ℓ r g ρ =
      loss r (remMass ℓ ρ) (leastMass ℓ ρ) * g^r := by
    unfold restricted rightArc value cap
    ring
  have h0 : 0 ≤ rightArc r g - restricted ℓ r g ρ := sub_nonneg.mpr (w.height idx.1)
  have h1 : (rightArc r g - restricted ℓ r g ρ)*g < ε := by
    rw [hmain]
    have hQ : ((r:ℝ)+1)*g^r*g/ε < ρ := by linarith
    have small := (div_lt_iff₀ he).mp hQ
    have hloss : loss r (remMass ℓ ρ) (leastMass ℓ ρ) * ρ ≤ (r:ℝ)+1 := by
      obtain ⟨_,_,pl,_,eqn,_⟩ := masses idx.1 hx
      have hp := mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity) pl.le
      unfold loss
      linarith only [mul_pos pl hx, hp, congrArg (fun z : ℝ => ((r:ℝ)+1)*z) eqn]
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [small, mul_le_mul_of_nonneg_right hloss (show 0 ≤ g^r*g by
      have : 0 < g := by linarith
      positivity)]
  have g0 : 0 < g := by linarith
  refine ⟨_,_,_,_,w,?_,?_⟩
  · rw [abs_sub_comm, abs_of_nonneg h0]
    exact lt_of_le_of_lt (le_mul_of_one_le_right h0 (by linarith : 1 ≤ g)) h1
  · rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg h0, abs_of_pos g0]
    exact h1

theorem high_solution (idx : admissibleIndex ℓ r) (hg : 2 ≤ g) (supply : Supply ℓ r) :
    envelope ℓ r (rightArc r g) (rightArc r g*g) ∧
    ∀ L c, ¬Realized ℓ r (rightArc r g) g L c :=
  ⟨⟨high_limit idx hg supply,fun _ hy => high_lower idx.1 hg hy⟩,
    fun _ _ => high_unattained idx hg⟩

end
end Transition
