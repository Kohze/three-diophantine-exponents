import TrPressure
import TrRowBlock

namespace Transition.Row.Path
noncomputable section

/-- Chosen starts of the last-hit chain. At its last step the
index in the top row drops from 3 to 2. -/
structure Trace {n : ℕ} (q : Path n) (ℓ r : ℕ) where
  S : ℕ → ℕ
  E : ℕ → ℕ
  last : q.Start (ℓ+1) (S r)
  runs : ∀ i, i < r → q.Link (ℓ+1) (r+1-i) (S i) (E i) (S (i+1))

namespace Trace

variable {n ℓ r : ℕ} {a g : ℝ} {q : Path n}
variable (z : Trace q ℓ r)

theorem start {i : ℕ} (hi : i ≤ r) : q.Start (ℓ+1) (z.S i) := by
  rcases Nat.eq_or_lt_of_le hi with he | hl
  · rw [he]; exact z.last
  · exact (z.runs i hl).start

theorem ordered {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : z.S i ≤ z.S j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have w := z.runs j (by omega)
    exact (ih (by omega)).trans (w.lt.le.trans w.bound)

def mass (i : ℕ) := q.M (z.S i+1) (ℓ+1)
def res (i : ℕ) := q.M (z.S i+1) ℓ
def top (i : ℕ) := q.U (z.S i+1) (ℓ+1) (r+2-i)
def gap (a : ℝ) (i : ℕ) :=
  (q.U (z.S (i+1)+1) (ℓ+1) (r+2) - q.U (z.E i) (ℓ+1) (r+2)) / a

theorem gap_mul (ha : 1 < a) (i : ℕ) :
    a * z.gap a i = q.U (z.S (i+1)+1) (ℓ+1) (r+2) - q.U (z.E i) (ℓ+1) (r+2) := by
  unfold gap
  exact mul_div_cancel₀ _ (by linarith)

theorem link {i : ℕ} (hi : i < r) (ha : 1 < a) :
    z.top i + z.res i + a * z.gap a i ≤ z.mass i + z.top (i+1) := by
  have b := z.runs i hi
  have W := q.chain_step b.start b.hit b.bound b.gap (show r+1-i ≤ r+2 by omega)
  rw [z.gap_mul ha]
  unfold top res mass
  rw [show r+2-i = r+1-i+1 by omega, show r+2-(i+1)=r+1-i by omega]
  linarith only [W, b.start.residual]

def ledger (hℓ : 0 < ℓ) (hd : ℓ+1 < n) (ha : 1 < a)
    (band : q.Band (ℓ+1) (r+2) a g) : Ledger a g r where
  M := z.mass
  P := z.res
  U := z.top
  H := z.gap a
  mass i _ := q.M_pos _ (by omega)
  residual i _ := by
    unfold res
    conv => rhs; arg 3; rw [show ℓ = ℓ-1+1 by omega]
    exact q.M_pos _ (by omega)
  init := by
    unfold top mass
    rw [Nat.sub_zero]
    exact (band _).1
  gap i hi := by
    have hg := q.U_mono (Nat.le_succ_of_le (z.runs i hi).bound) (ℓ+1) (r+2)
    exact div_nonneg (sub_nonneg.mpr hg) (by linarith)
  cost i hi := by
    have b := z.runs i hi
    have hlo := (band (z.S (i+1)+1)).1
    have hhi := (band (z.E i)).2
    rw [b.bottom] at hhi
    apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
    unfold mass
    linarith only [hlo,hhi,z.gap_mul ha i]
  link i hi := z.link hi ha

theorem top_last : z.top r = q.U (z.S r+1) (ℓ+1) 2 := by
  unfold top
  rw [show r+2-r = 2 by omega]

theorem numeric_cross (i : ℕ) (hi : i < r) (hne : z.res i ≠ z.res r) :
    z.mass 0 ≤ z.res 0 + z.res r := by
  have h0i := z.ordered (Nat.zero_le i) hi.le
  have hir := z.ordered hi.le le_rfl
  have h0r := h0i.trans hir
  have ch : q.M (z.S 0+1) ℓ ≠ q.M (z.S r+1) ℓ := by
    intro he
    apply hne
    exact le_antisymm (q.M_mono (Nat.succ_le_succ hir) _) (he.ge.trans (q.M_mono (Nat.succ_le_succ h0i) _))
  exact z.last.cross_residual h0r ch

theorem crosses (hℓ : 0 < ℓ) (hd : ℓ+1 < n) (ha : 1 < a)
    (band : q.Band (ℓ+1) (r+2) a g) :
    (z.ledger hℓ hd ha band).Crosses := by
  intro hn
  change ¬∀ i, i<r → z.res i = z.res r at hn
  push Not at hn
  obtain ⟨i,hi,hh⟩ := hn
  exact z.numeric_cross i hi hh


/-- Backward selection of the last run hitting each successive rank.
Only the one-step predecessor property is needed. -/
theorem collect {N t d b : ℕ} (ht : q.Start (ℓ+1) t)
    (late : b + 2*N*r ≤ t) (hd : ℓ+1+d+r ≤ n)
    (prev : ∀ i w, ℓ+1+i < n → q.Start (ℓ+1) w → 2*N ≤ w →
      ∃ s e, w ≤ s + 2*N ∧ q.Link (ℓ+1) i s e w) :
    ∃ S E : ℕ → ℕ, S r = t ∧ b ≤ S 0 ∧
        ∀ i, i < r → q.Link (ℓ+1) (d+r-1-i) (S i) (E i) (S (i+1)) := by
  induction r generalizing t d with
  | zero =>
    exact ⟨fun _ => t,fun _ => 0,rfl,by simpa using late,fun i hi => by omega⟩
  | succ r ih =>
    rw [Nat.mul_succ] at late
    obtain ⟨s,e,hse,hrun⟩ := prev d t (by omega) ht (by omega)
    obtain ⟨S,E,hs,hb,hsys⟩ := ih (t:=s) (d:=d+1) hrun.start (by omega) (by omega)
    refine ⟨fun i => if i ≤ r then S i else t,
      fun i => if i < r then E i else e, by simp, by simpa using hb, ?_⟩
    intro i hi
    by_cases h : i < r
    · simp only [ite_eq_left h, ite_eq_left h.le, ite_eq_left (show i+1 ≤ r by omega)]
      rw [show d+r.succ-1-i = d+1+r-1-i by omega]
      exact hsys i h
    · have h' : i = r := by omega
      subst i
      simpa [hs,show d+r.succ-1-r = d by omega] using hrun

theorem extract {N t b : ℕ} (ht : q.Start (ℓ+1) t)
    (late : b + 2*N*r ≤ t) (hd : ℓ+1+(r+2) ≤ n)
    (prev : ∀ i w, ℓ+1+i < n → q.Start (ℓ+1) w → 2*N ≤ w →
      ∃ s e, w ≤ s + 2*N ∧ q.Link (ℓ+1) i s e w) :
    ∃ z : Trace q ℓ r, z.S r = t ∧ b ≤ z.S 0 := by
  obtain ⟨S,E,hS,hb,hr⟩ := collect (d:=2) ht late (by omega) prev
  refine ⟨⟨S,E,by rwa [hS],fun i hi => ?_⟩,hS,hb⟩
  rw [show r+1-i = 2+r-1-i by omega]
  exact hr i hi

end Trace
end
end Transition.Row.Path
