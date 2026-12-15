import TrNatBase

/-! The geometric witness rows for the natural triple.
The residual is defined across arbitrarily many period joins. In particular,
a period may have fewer excursions than the number of top ranks. -/

namespace Transition.Natural
open Window

noncomputable section

variable {ℓ r s i j : ℕ} {G R l : ℝ}

namespace Witness

/-- At every start past zero, count the completed resets up to the
preceding start. The next reset occurs immediately after a multiple of s. -/
def residual (G R l : ℝ) (s i : ℕ) : ℝ :=
  if i = 0 then R else (G^s)^((i-1)/s) * (1-l)

def d (G R l : ℝ) (s i : ℕ) : ℝ := G^i - residual G R l s i

structure Data (ℓ s : ℕ) (G R l : ℝ) : Prop where
  hl : 0 < ℓ
  hs : 0 < s
  large : 64 ≤ G
  rp : 0 < R
  lp : 0 < l
  order : l ≤ R
  balance : G^s * R = 1-l
  mass : l * geom (G^s) ℓ = R

theorem Data.one (p : Data ℓ s G R l) : 1 < G := by linarith only [p.large]
theorem Data.pos (p : Data ℓ s G R l) : 0 < G := zero_lt_one.trans p.one
theorem Data.scale (p : Data ℓ s G R l) : 1 < G^s := one_lt_pow₀ p.one p.hs.ne'
theorem Data.lsmall (p : Data ℓ s G R l) : 0 < 1-l :=
  p.balance ▸ mul_pos (pow_pos p.pos _) p.rp

theorem res_in (hi : 0 < i) (hi' : i ≤ s) : residual G R l s i = 1-l := by
  rw [residual,ite_eq_right hi.ne',Nat.div_eq_of_lt (by omega : i-1 < s),pow_zero,one_mul]

theorem d_zero (G R l : ℝ) (s : ℕ) : d G R l s 0 = 1-R := by
  simp [d,residual]

theorem d_in (hi : 0 < i) (hi' : i ≤ s) : d G R l s i = G^i - (1-l) := by
  rw [d,res_in hi hi']

theorem d_scale (p : Data ℓ s G R l) (i : ℕ) :
    d G R l s (s+i) = G^s * d G R l s i := by
  have hs := p.hs
  by_cases hz : i = 0
  · subst i
    rw [Nat.add_zero,d_in hs le_rfl,d_zero,← p.balance]
    ring
  unfold d residual
  rw [ite_eq_right (by omega : s+i ≠ 0),ite_eq_right hz,show s+i-1 = i-1+s by omega,
      Nat.add_div_right _ hs,pow_succ,pow_add]
  ring

theorem res_bounds (p : Data ℓ s G R l) (i : ℕ) :
    0 < residual G R l s i ∧ G * residual G R l s i ≤ G^i := by
  have hp := p.pos
  have hs := p.hs
  by_cases hz : i=0
  · subst i
    rw [residual,ite_eq_left rfl,pow_zero]
    have h := pow_le_pow_right₀ p.one.le (show 1 ≤ s from hs)
    rw [pow_one] at h
    exact ⟨p.rp,(mul_le_mul_of_nonneg_right h p.rp.le).trans
      (p.balance.trans_le (sub_le_self _ p.lp.le))⟩
  rw [residual,ite_eq_right hz]
  refine ⟨mul_pos (by positivity) p.lsmall,?_⟩
  rw [← pow_mul]
  have h := pow_le_pow_right₀ p.one.le (Nat.mul_div_le (i-1) s)
  calc
    _ ≤ G * G^(i-1) := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity) (sub_le_self _ p.lp.le)).trans h) hp.le
    _ = G^i := by rw [← pow_succ',show i-1+1=i by omega]

theorem d_bounds (p : Data ℓ s G R l) (i : ℕ) :
    (G-1)*G^i ≤ G * d G R l s i ∧ d G R l s i ≤ G^i := by
  obtain ⟨u,v⟩ := res_bounds p i
  unfold d
  constructor <;> linarith only [u,v]

theorem d_pos (p : Data ℓ s G R l) (i : ℕ) : 0 < d G R l s i := by
  have hp := p.pos
  have h := (mul_pos (sub_pos.mpr p.one) (pow_pos hp i)).trans_le (d_bounds p i).1
  exact pos_of_mul_pos_right h hp.le

theorem d_mono (p : Data ℓ s G R l) (hi : i ≤ j) :
    d G R l s i ≤ d G R l s j := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
  apply le_of_mul_le_mul_left _ p.pos
  calc
    _ ≤ G * G^i := mul_le_mul_of_nonneg_left (d_bounds p i).2 p.pos.le
    _ = G^(i+1) := (pow_succ' _ _).symm
    _ ≤ G^j := pow_le_pow_right₀ p.one.le h
    _ ≤ (G-1)*G^j := le_mul_of_one_le_left (pow_nonneg p.pos.le _) (by linarith only [p.large])
    _ ≤ _ := (d_bounds p j).1

theorem base_bounds (large : 64 ≤ G) (r : ℕ) :
    geom G r + 2*G^r ≤ base r G ∧ G*base r G ≤ (G-1)*geom G (r+2) := by
  have hg : 1 ≤ G := by linarith
  have hp : 0 < G := by linarith
  have h1 := mul_le_mul_of_nonneg_right (show 2 ≤ G-2 by linarith) (pow_nonneg hp.le r)
  have h2 : 0 ≤ geom G r := Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _
  have h3 := le_mul_of_one_le_right h2 (show 1 ≤ G-1 by linarith)
  rw [geom_sub] at h3
  have h4 := geom_sub G (r+2)
  rw [pow_add] at h4
  have h5 := geom_sub G r
  have h6 := le_mul_of_one_le_left (pow_nonneg hp.le r) hg
  unfold base cap
  constructor
  · exact add_le_add le_rfl h1
  · linarith only [h3,h4,h5,h6]

theorem base_pos (large : 64 ≤ G) (r : ℕ) : 0 < base r G := by
  have hp : 0 < G := by linarith
  have hx : 0 ≤ geom G r := Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _
  exact lt_of_lt_of_le (by positivity) (base_bounds large r).1

theorem shifted_sum (G : ℝ) (i n : ℕ) :
    (∑ j ∈ Finset.range n, G^(i+j)) = geom G n * G^i := by
  rw [← geom_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_add,mul_comm]

/-- Every window, including windows crossing several period joins. -/
theorem fits (p : Data ℓ s G R l) (r i : ℕ) :
    Fits r i (base r G * G^i) (d G R l s) := by
  have hp := p.pos
  obtain ⟨hl,hu⟩ := base_bounds p.large r
  constructor
  · have h1 : (∑ j ∈ Finset.range r, d G R l s (i+j)) ≤
        ∑ j ∈ Finset.range r, G^(i+j) := Finset.sum_le_sum fun j _ => (d_bounds p (i+j)).2
    have h2 := (d_bounds p (i+r)).2
    rw [shifted_sum] at h1
    rw [pow_add] at h2
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le i)]
  · apply le_of_mul_le_mul_left _ hp
    have h1 : (∑ j ∈ Finset.range (r+2), (G-1)*G^(i+j)) ≤
        ∑ j ∈ Finset.range (r+2), G*d G R l s (i+j) :=
      Finset.sum_le_sum fun j _ => (d_bounds p (i+j)).1
    rw [← Finset.mul_sum,← Finset.mul_sum,shifted_sum] at h1
    linarith only [h1,mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le i)]

def c (G R l : ℝ) (s r : ℕ) := tailC r (base r G) (fun i => G^i) (d G R l s)

theorem c_bounds (p : Data ℓ s G R l) (r i : ℕ) :
    d G R l s (i+r) ≤ c G R l s r i ∧ c G R l s r i ≤ d G R l s (i+r+1) := by
  obtain ⟨C,h1,h2,h3⟩ := fits_iff.mp (fits p r i)
  have he : c G R l s r i = C := by
    unfold c tailC
    linarith only [h3]
  rw [he]
  exact ⟨h1,h2⟩

theorem c_scale (p : Data ℓ s G R l) (r : ℕ) :
    c G R l s r s = G^s * c G R l s r 0 := by
  have he : (∑ j ∈ Finset.range (r+1), d G R l s (s+j)) =
      (∑ j ∈ Finset.range (r+1), G^s * d G R l s j) :=
    Finset.sum_congr rfl (fun j _ => d_scale p j)
  rw [← Finset.mul_sum] at he
  unfold c tailC
  simp only [he,zero_add,pow_zero]
  ring

def bottom (ℓ s : ℕ) (G R l : ℝ) := bottomRow ℓ (G^s) l (d G R l s)

theorem bottom_res (ℓ s : ℕ) (G R l : ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range ℓ, bottom ℓ s G R l i j) =
      geom (G^s) ℓ * l * (if i=0 then 1 else G^s) := by
  rw [← geom_mul, ← sum_scale]
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (Finset.mem_range.mp hj)

theorem bottom_total (p : Data ℓ s G R l) (hi : i ≤ s) :
    (∑ j ∈ Finset.range (ℓ+1), bottom ℓ s G R l i j) = G^i := by
  rw [Finset.sum_range_succ,bottom_res,mul_comm (geom (G^s) ℓ),p.mass]
  have h : bottom ℓ s G R l i ℓ = d G R l s i := ite_eq_right (lt_irrefl _)
  rw [h]
  by_cases hz : i = 0
  · subst i
    simp [d_zero]
  · rw [ite_eq_right hz,d_in (by omega) hi,mul_comm R,p.balance]
    ring

theorem sorted (p : Data ℓ s G R l) (i : ℕ) : Sorted (ℓ+1) (bottom ℓ s G R l i) := by
  intro x y hxy hy
  have hp := p.pos
  have hl := p.lp
  have hfac : 0 ≤ (if i=0 then (1:ℝ) else G^s) := by split <;> positivity
  unfold bottom bottomRow
  by_cases hx : x < ℓ
  · rw [ite_eq_left hx]
    by_cases hy' : y < ℓ
    · rw [ite_eq_left hy']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.scale.le hxy) hl.le) hfac
    · rw [ite_eq_right hy']
      apply le_trans _ (d_mono p (Nat.zero_le i))
      rw [d_zero, ← bottom_last p.balance p.mass]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.scale.le hx) hl.le
      rw [pow_succ] at h
      have hf : (if i=0 then (1:ℝ) else G^s) ≤ G^s := by
        split
        · exact p.scale.le
        · exact le_rfl
      exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) (by linarith only [h])
  rw [ite_eq_right hx,ite_eq_right (by omega : ¬ y < ℓ)]

theorem replace (p : Data ℓ s G R l) (i : ℕ) :
    Replacement (ℓ+1) (bottom ℓ s G R l i) (bottom ℓ s G R l (i+1)) := by
  refine ⟨sorted p i, sorted p (i+1), ?_, ?_⟩
  · simp only [Nat.add_sub_cancel,bottom,bottomRow,lt_self_iff_false,ite_false]
    exact d_mono p (by omega)
  by_cases hz : i = 0
  · subst i
    refine ⟨0,by omega,by omega,?_⟩
    intro x _ hx
    unfold bottom
    rw [bottomRow,bottomRow,ite_eq_left (by omega : x < ℓ)]
    by_cases hx' : x+1 < ℓ
    · rw [ite_eq_left hx']
      simp [pow_succ]
      ring
    · rw [ite_eq_right hx',d_zero,← bottom_last p.balance p.mass,← show x+1=ℓ by omega,pow_succ]
      simp
      ring
  · refine ⟨ℓ,by omega,?_,by omega⟩
    intro x hx
    simp [bottom,bottomRow,hx,hz]

theorem rows (p : Data ℓ s G R l) (r : ℕ) :
    Rows s r ℓ G (base r G) (G^s) (fun i => G^i) (bottom ℓ s G R l)
      (topRow r (d G R l s) (c G R l s r)) := by
  have hd : ∀ x y, x ≤ y → y ≤ s+r+1 → d G R l s x ≤ d G R l s y :=
    fun _ _ h _ => d_mono p h
  have hc : ∀ i, i ≤ s → d G R l s (i+r) ≤ c G R l s r i ∧
      c G R l s r i ≤ d G R l s (i+r+1) := fun i _ => c_bounds p r i
  have hs := p.hs
  refine ⟨p.hs,base_pos p.large _,p.one,p.scale,pow_zero _,rfl,
    fun i _ => pow_pos p.pos i,fun i _ => pow_lt_pow_right₀ p.one (Nat.lt_succ_self i),
    fun i _ => (pow_succ' G i).le,pow_succ' G 0,?_,?_,
    fun _ hi => bottom_total p hi,fun i _ => top_sum r _ (fun j => G^j) _ i,
    fun _ hi => top_step hd hc hi,fun i _ => replace p i,?_,?_,?_⟩
  · intro i _ j _
    have hl := p.lp
    have hp := p.pos
    unfold bottom bottomRow
    split
    · split <;> positivity
    · exact d_pos p i
  · intro i hi j hj
    have h := top_sorted hd hc hi 0 j (by omega) hj
    simp only [topRow,Nat.zero_lt_succ,ite_true,Nat.add_zero] at h
    exact (d_pos p i).trans_le h
  · intro i _
    simp [bottom,bottomRow,topRow]
  · intro j _
    unfold bottom bottomRow
    split
    · rw [ite_eq_right hs.ne',ite_eq_left (rfl : (0:ℕ) = 0)]
      ring
    · exact d_scale p 0
  · intro j _
    unfold topRow
    split
    · rw [zero_add]
      exact d_scale p j
    · exact c_scale p r

theorem initial (p : Data ℓ s G R l) (r : ℕ) (u : ℕ → ℝ) :
    lowSum ℓ (frame (ℓ+1) (r+2) (bottom ℓ s G R l 0) u) = R := by
  unfold lowSum
  calc
    _ = ∑ j ∈ Finset.range ℓ, bottom ℓ s G R l 0 j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact frame_bottom _ _ (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    _ = R := by rw [bottom_res,ite_eq_left rfl,mul_one,mul_comm,p.mass]

end Witness

/-- No lower bound on s other than positivity is needed. The witness
contains exactly s excursions even for a single excursion or two top ranks. -/
theorem witness_rows_all (hl : 0 < ℓ) (large : 64 ≤ G) (hs : 0 < s) :
    ∃ M B T, Rows s r ℓ G (base r G) (G^s) M B T ∧
      lowSum ℓ (frame (ℓ+1) (r+2) (B 0) (T 0)) = remMass ℓ (G^s) := by
  have hp : 0 < G := by linarith
  obtain ⟨hr,_,hsmall,horder,hbalance,hmass,_⟩ := masses hl (pow_pos hp s)
  have p : Witness.Data ℓ s G (remMass ℓ (G^s)) (leastMass ℓ (G^s)) :=
    ⟨hl,hs,large,hr,hsmall,horder,hbalance,hmass⟩
  exact ⟨_,_,_,Witness.rows p r,Witness.initial p r _⟩

theorem witness_rows (hl : 0 < ℓ) (large : 64 ≤ G) (hs : 2*(r+2)+1 ≤ s) :
    ∃ M B T, Rows s r ℓ G (base r G) (G^s) M B T ∧
      lowSum ℓ (frame (ℓ+1) (r+2) (B 0) (T 0)) = remMass ℓ (G^s) :=
  witness_rows_all hl large (by omega)

end
end Transition.Natural
