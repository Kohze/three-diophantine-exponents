import TrFlexPath
import TrNonsemi

/-!
# Uniform complexity of the one-dimensional fibers

Here the dilation of a single fiber need not be discrete. Instead we bound
the number of disjoint intervals on which the predicate can change truth,
uniformly over the fixed first and second coordinates.
-/

namespace Transition

noncomputable section

namespace Triples

theorem degree_bound (p : MvPolynomial (Fin 3) ℝ) :
    ∃ D : ℕ, ∀ a b, ∃ q : Polynomial ℝ, q.natDegree ≤ D ∧
      ∀ L, MvPolynomial.eval (coord a b L) p = Polynomial.eval L q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, fun _ _ => ⟨Polynomial.C c, (Polynomial.natDegree_C c).le,
      fun L => by rw [MvPolynomial.eval_C, Polynomial.eval_C]⟩⟩
  | add p q hp hq =>
    obtain ⟨D, hd⟩ := hp
    obtain ⟨E, he⟩ := hq
    refine ⟨max D E, ?_⟩
    intro a b
    obtain ⟨u, du, hu⟩ := hd a b
    obtain ⟨v, dv, hv⟩ := he a b
    exact ⟨u+v, (Polynomial.natDegree_add_le u v).trans (max_le_max du dv),
      fun L => by rw [map_add, hu, hv, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨D, hd⟩ := hp
    refine ⟨D+1, ?_⟩
    intro a b
    obtain ⟨u, du, hu⟩ := hd a b
    let v : Polynomial ℝ :=
      if i = 0 then Polynomial.C a else if i = 1 then Polynomial.C b else Polynomial.X
    have dv : v.natDegree ≤ 1 := by
      unfold v
      split_ifs <;> simp
    refine ⟨u*v, Polynomial.natDegree_mul_le.trans (Nat.add_le_add du dv), ?_⟩
    intro L
    rw [map_mul, hu, MvPolynomial.eval_X, Polynomial.eval_mul]
    unfold coord v
    split_ifs <;> simp

/-- All changes of truth must pass at least one of the designated points. -/
def Cuts (P : ℝ → Prop) (s : Finset ℝ) : Prop :=
  ∀ x y, x ≤ y → (∀ z ∈ s, z ∉ Set.Icc x y) → (P x ↔ P y)

private theorem atom_cuts (q : Polynomial ℝ) :
    Cuts (fun L => 0 ≤ Polynomial.eval L q) q.roots.toFinset := by
  intro x y hxy h
  by_cases hq : q = 0
  · simp [hq]
  have no : ∀ z ∈ Set.Icc x y, Polynomial.eval z q ≠ 0 := by
    intro z hz h0
    exact h z (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)) hz
  constructor
  · intro hn
    by_contra! h'
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy q.continuous.continuousOn
      (show 0 ∈ Set.Icc (Polynomial.eval y q) (Polynomial.eval x q) from ⟨h'.le, hn⟩)
    exact no z hz he
  · intro hn
    by_contra! h'
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy q.continuous.continuousOn
      (show 0 ∈ Set.Icc (Polynomial.eval x q) (Polynomial.eval y q) from ⟨h'.le, hn⟩)
    exact no z hz he

theorem Semi.uniform {P : ℝ → ℝ → ℝ → Prop} (hp : Semi P) :
    ∃ D : ℕ, ∀ a b, ∃ s : Finset ℝ, s.card ≤ D ∧ Cuts (P a b) s := by
  induction hp with
  | atom p =>
    obtain ⟨D,hd⟩ := degree_bound p
    refine ⟨D, ?_⟩
    intro a b
    obtain ⟨q, hq, he⟩ := hd a b
    refine ⟨q.roots.toFinset,
      q.roots.toFinset_card_le.trans ((Polynomial.card_roots' q).trans hq), ?_⟩
    intro x y hxy h
    simpa only [he] using atom_cuts q x y hxy h
  | compl _ ih =>
    obtain ⟨D,hd⟩ := ih
    refine ⟨D, ?_⟩
    intro a b
    obtain ⟨s,hs,cs⟩ := hd a b
    exact ⟨s, hs, fun x y hxy h => not_congr (cs x y hxy h)⟩
  | inter _ _ ih ih' =>
    obtain ⟨D,hd⟩ := ih
    obtain ⟨E,he⟩ := ih'
    refine ⟨D+E, ?_⟩
    intro a b
    obtain ⟨s,hs,cs⟩ := hd a b
    obtain ⟨t,ht,ct⟩ := he a b
    exact ⟨s ∪ t, (Finset.card_union_le s t).trans (Nat.add_le_add hs ht),
      fun x y hxy h => and_congr
        (cs x y hxy (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))))
        (ct x y hxy (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz))))⟩
  | union _ _ ih ih' =>
    obtain ⟨D,hd⟩ := ih
    obtain ⟨E,he⟩ := ih'
    refine ⟨D+E, ?_⟩
    intro a b
    obtain ⟨s,hs,cs⟩ := hd a b
    obtain ⟨t,ht,ct⟩ := he a b
    exact ⟨s ∪ t, (Finset.card_union_le s t).trans (Nat.add_le_add hs ht),
      fun x y hxy h => or_congr
        (cs x y hxy (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))))
        (ct x y hxy (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz))))⟩

/-- The j-th candidate band ends before ρ^(j+1) for all 1 ≤ j ≤ D+1
as soon as ρ > 2^(D+1) and the upper base is at most 2ρ. -/
theorem separated {D j : ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    (large : 2^(D+1) < ρ) (hj : j ≤ D+1) :
    (2*ρ)^j < ρ^(j+1) := by
  have hp := zero_lt_one.trans hρ
  have low := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_lt large
  rw [mul_pow, pow_succ']
  exact mul_lt_mul_of_pos_right low (pow_pos hp j)

/-- Each of D+1 disjoint half-open power intervals needs its own cut. -/
theorem many_cuts {P : ℝ → Prop} {s : Finset ℝ} {D : ℕ} {ρ : ℝ}
    (cuts : Cuts P s) (hρ : 1 < ρ) (large : 2^(D+1) < ρ)
    (inside : ∀ j : ℕ, 0 < j → P (ρ^j))
    (outside : ∀ L, P L → ∃ k : ℕ, ρ^k ≤ L ∧ L ≤ (2*ρ)^k) :
    D < s.card := by
  have hp := zero_lt_one.trans hρ
  have hit : ∀ i : Fin (D+1), ∃ z : ↥s,
      ρ^(i.val+1) ≤ (z:ℝ) ∧ (z:ℝ) < ρ^(i.val+1+1) := by
    intro i
    let j := i.val+1
    have le : j ≤ D+1 := i.isLt
    have rising := separated hρ large le
    obtain ⟨y,hlo,hhi⟩ := exists_between rising
    have hxy : ρ^j ≤ y :=
      (pow_le_pow_left₀ hp.le (by linarith : ρ ≤ 2*ρ) j).trans hlo.le
    have absent : ¬ P y := by
      intro hy
      obtain ⟨k, hk, hk'⟩ := outside y hy
      have hkj : k ≤ j := by
        by_contra! h
        exact hhi.not_ge ((pow_le_pow_right₀ hρ.le h).trans hk)
      exact hlo.not_ge (hk'.trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 2*ρ) hkj))
    by_contra missing
    apply absent
    apply (cuts _ _ hxy ?_).mp (inside j (Nat.succ_pos _))
    intro z hz hmem
    exact missing ⟨⟨z,hz⟩, hmem.1, hmem.2.trans_lt hhi⟩
  let f := fun i => Classical.choose (hit i)
  have strict : StrictMono f := by
    intro i j hij
    have less : i.val+1+1 ≤ j.val+1 := Nat.succ_le_succ (show i.val+1 ≤ j.val from hij)
    exact (Classical.choose_spec (hit i)).2.trans_le
      ((pow_le_pow_right₀ hρ.le less).trans (Classical.choose_spec (hit j)).1)
  have cardinal := Fintype.card_le_of_injective f strict.injective
  simpa using cardinal

end Triples

/-- Only the necessary bound on dilations is needed, together with the
ordinary optimal period and its repetitions. -/
theorem two_not_semialgebraic {r : ℕ} (hr : 0 < r) :
    ¬ Triples.Semi (periodTriples 1 r) := by
  intro h
  obtain ⟨D,hd⟩ := h.uniform
  obtain ⟨B,hB⟩ := ready_eventually r 2
  let ρ := max B (2^(D+1)+1)
  have ready := hB ρ (le_max_left _ _)
  have large : 2^(D+1) < ρ :=
    lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)
  obtain ⟨h16,hrho,_⟩ := cutoff_spec ready.1
  have hp : 1 < ρ := by linarith
  obtain ⟨hlo,hhi⟩ := ratio_bounds (by decide : 0 < 1) h16.le
  let a := leftArc 1 r ρ
  let g := ratio 1 ρ
  obtain ⟨s,hs,cuts⟩ := hd a (a*g)
  apply (not_lt_of_ge hs)
  apply Triples.many_cuts cuts hp large
  · intro j hj
    have idx : admissibleIndex 1 r := ⟨by decide, Or.inl hr⟩
    obtain ⟨_,c,_,w,_⟩ := left_boundary idx ready
    exact ⟨g,j*c,realized_iff_affine.mp (w.repeat_power hj),rfl⟩
  · rintro L ⟨q,c,w,e⟩
    have path := realized_iff_affine.mpr w
    have eq : g = q := mul_left_cancel₀ path.1.ne' e
    rw [← eq] at path
    obtain ⟨j,_,hj,hj'⟩ := two_dilation_necessary hr ready path
    have rn := Nat.cast_nonneg (α := ℝ) r
    have lo : 0 ≤ ρ + (r : ℝ)*(ratio 1 ρ - 1) :=
      add_nonneg (by linarith) (mul_nonneg rn (by linarith))
    have hi : ρ + (r : ℝ)*(ratio 1 ρ - 1) ≤ 2*ρ := by
      linarith only [mul_le_mul_of_nonneg_left hhi.le rn, hrho]
    exact ⟨j, hj, hj'.trans (pow_le_pow_left₀ lo hi j)⟩

/-- Nonsemialgebraicity of periodic extrema with dilation for all
intermediate pairs other than k = m = 2. -/
theorem triples_not_semialgebraic {ℓ r : ℕ} (idx : admissibleIndex ℓ r) :
    ¬ Triples.Semi (periodTriples ℓ r) := by
  obtain ⟨hl, hr⟩ := idx
  by_cases h : ℓ = 1
  · subst ℓ
    exact two_not_semialgebraic (by omega)
  · exact periodTriples_not_semialgebraic r (by omega)

end
end Transition
