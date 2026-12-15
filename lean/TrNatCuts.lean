import TrNatClosure

/-!
# Separated fibers of the three natural quantities

The estimates in Supply allow W to range from A G^s to 4 A G^(2s).
They need not locate the witness in an individual band. We place a gap
after band 2s and start the next witness at 3s. The resulting disjoint
intervals force arbitrarily many changes of truth along a single line.
-/

namespace Transition.Natural

noncomputable section

variable {ℓ r j s : ℕ} {G A : ℝ}

namespace Separation

/-- A coarse sufficient cutoff, valid simultaneously for all smaller j. -/
theorem gap (ha : 0 < A) (large : 64 ≤ G) (far : 4096 * (2:ℝ)^j < G-8) :
    high A G j < low A G (j+1) := by
  have gp : 0 < G := by linarith
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ G+8)
    (by linarith : G+8 ≤ 2*(G-8)) j
  rw [mul_pow] at h
  have h₁ := mul_le_mul_of_nonneg_left h (mul_pos ha gp).le
  have h₂ := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right far (pow_pos (by linarith : 0 < G-8) j)) (mul_pos ha gp)
  unfold high low
  rw [pow_succ]
  linarith only [h₁,h₂]

theorem next (ha : 0 < A) (large : 64 ≤ G) (hs : 2 ≤ s) :
    low A G (2*s+1) ≤ A*G^(3*s) := by
  have gp : 1 ≤ G := by linarith
  have gp' := zero_lt_one.trans_le gp
  calc
    low A G (2*s+1) ≤ A*G * G^(2*s+1) := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by linarith : 0 ≤ G-8)
        (by linarith : G-8 ≤ G) _) (pow_nonneg (by linarith) _) (mul_pos ha gp').le
      linarith only [mul_pos ha gp']
    _ = A * G^(2*s+2) := by rw [pow_succ' G (2*s+1), ← mul_assoc]
    _ ≤ A * G^(3*s) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ gp (by omega)) ha.le

theorem witness_le (ha : 0 < A) (large : 64 ≤ G) (s : ℕ) :
    4*A*G^(2*s) ≤ high A G (2*s) := by
  have gp : 0 < G := by linarith
  apply mul_le_mul _ (pow_le_pow_left₀ gp.le (by linarith : G ≤ G+8) _)
    (pow_nonneg gp.le _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left large ha.le,ha]

/-- Every gap detected this way requires a separate point of the cut set. -/
theorem forced (need : Necessary ℓ r) (supply : Supply ℓ r)
    (large : 64 ≤ G) (hs : 2*(r+2)+1 ≤ s) (far : 4096 * (2:ℝ)^(2*s) < G-8)
    {S : Finset ℝ} (cuts : Triples.Cuts (spectrum ℓ r (base r G) (base r G*G)) S) :
    ∃ z : ↥S, base r G * G^s ≤ (z:ℝ) ∧ (z:ℝ) < base r G * G^(3*s) := by
  obtain ⟨W, w, lo, hi⟩ := supply large s hs
  have mem : spectrum ℓ r (base r G) (base r G*G) W :=
    fun ε hε => ⟨_,_,_,w,by simpa,by simpa,by simpa⟩
  have hp : 0 < base r G := by linarith only [base_height r large,large]
  obtain ⟨y,hlo,hhi⟩ := exists_between (gap hp large far)
  have no : ¬ spectrum ℓ r (base r G) (base r G*G) y := by
    intro hy
    exact (below_or_above need large hy (2*s)).elim hlo.not_ge hhi.not_ge
  have wy := hi.trans ((witness_le hp large s).trans hlo.le)
  by_contra missing
  apply no
  apply (cuts _ _ wy ?_).mp mem
  intro z hz hmem
  exact missing ⟨⟨z,hz⟩,lo.trans hmem.1,
    hmem.2.trans_lt (hhi.trans_le (next hp large (by omega)))⟩

def index (r i : ℕ) := (2*(r+2)+1)*3^i

theorem index_mono (r : ℕ) : Monotone (index r) := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) h)

theorem index_next (r i : ℕ) : index r (i+1) = 3 * index r i := by
  unfold index
  rw [pow_succ]
  ring

end Separation

open Separation

/-- An explicit lower bound on the complexity of one fiber. This applies
to every large enough G once the desired number D+1 of cuts is fixed. -/
theorem many_cuts (need : Necessary ℓ r) (supply : Supply ℓ r)
    (D : ℕ) (large : 64 ≤ G) (far : 4096 * (2:ℝ)^(2*index r D) < G-8)
    {S : Finset ℝ} (cuts : Triples.Cuts (spectrum ℓ r (base r G) (base r G*G)) S) :
    D < S.card := by
  have hp : 0 < base r G := by linarith only [base_height r large,large]
  have hits : ∀ i : Fin (D+1), ∃ z : ↥S, base r G * G^(index r i.val) ≤ (z:ℝ) ∧
      (z:ℝ) < base r G * G^(3*index r i.val) := by
    intro i
    apply forced need supply large _ _ cuts
    · have h := index_mono r (Nat.zero_le i.val)
      simpa only [index, pow_zero, mul_one] using h
    · have le := index_mono r (show i.val ≤ D by omega)
      have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.mul_le_mul_left 2 le)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left p (by norm_num)) far
  let f := fun i => Classical.choose (hits i)
  have strict : StrictMono f := by
    intro i j hij
    have le : 3 * index r i.val ≤ index r j.val := by
      rw [← index_next]
      exact index_mono r (show i.val+1 ≤ j.val from hij)
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ G) le) hp.le
    exact (Classical.choose_spec (hits i)).2.trans_le
      (h.trans (Classical.choose_spec (hits j)).1)
  have bound := Fintype.card_le_of_injective f strict.injective
  simpa using bound

/-- The cuts cannot be bounded uniformly in the first two coordinates. -/
theorem no_uniform_cuts (need : Necessary ℓ r) (supply : Supply ℓ r) :
    ¬ ∃ D : ℕ, ∀ a b, ∃ S : Finset ℝ, S.card ≤ D ∧ Triples.Cuts (spectrum ℓ r a b) S := by
  rintro ⟨D,hD⟩
  let G := 64 + 4096 * (2:ℝ)^(2*index r D)
  have large : 64 ≤ G := le_add_of_nonneg_right (by positivity)
  have far : 4096 * (2:ℝ)^(2*index r D) < G-8 := by unfold G; linarith
  obtain ⟨S,hs,cuts⟩ := hD (base r G) (base r G*G)
  exact hs.not_gt (many_cuts need supply D large far cuts)

/-- The closure of the finite natural triples is not semialgebraic. -/
theorem not_semi (need : Necessary ℓ r) (supply : Supply ℓ r) :
    ¬ Triples.Semi (spectrum ℓ r) :=
  fun h => no_uniform_cuts need supply h.uniform

end
end Transition.Natural
