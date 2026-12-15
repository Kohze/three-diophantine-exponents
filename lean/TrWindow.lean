import TrWindowBounds

/-! Window estimates for one complete period. Use indices 1 through N:
the final start represents the distinguished start scaled by ρ. -/

namespace Transition.Window

noncomputable section

/-- Sufficient inequalities for the construction. Write l for λ, r for k−2. -/
structure Parameters (r : ℕ) (g R l ρ s : ℝ) : Prop where
  hg : 15/8 ≤ g
  hR : 0 < R
  hl : 0 < l
  hl' : l < 1/2
  hρ : 1 < ρ
  hδ : 2 - R - l ≤ g
  hd : 0 < loss r R l
  balance : ρ * R = 1 - l
  small : ((r : ℝ)+2)*R*g^r ≤ 1
  hs : 1 < s
  gap : 7/8 * g^r ≤ geom s (r+2) - value g R l r

/-- Conditions on the bottom sums. The last pad continues into the next
period for at most k−1 ratios, where these are the first ratios again. -/
structure Path (N r : ℕ) (g s ρ : ℝ) (M : ℕ → ℝ) : Prop where
  length : 2*(r+2) ≤ N
  init : M 0 = 1
  final : M N = ρ
  lower : ∀ i, i < N → s * M i ≤ M (i+1)
  upper : ∀ i, i < N → M (i+1) ≤ g * M i
  first : ∀ i, i < r+2 → M (i+1) = g * M i
  last : ∀ i, N ≤ i+(r+2) → i < N+(r+2) → M (i+1) = g * M i

/-- Maximum bottom entry at indices 1 to N+k−1, extending across one join. -/
def D (N : ℕ) (ρ l : ℝ) (M : ℕ → ℝ) (i : ℕ) : ℝ :=
  M i - if i ≤ N then 1-l else ρ * (1-l)

/-- The two inequalities of (13) for start i. -/
def Fits (r i : ℕ) (T : ℝ) (d : ℕ → ℝ) : Prop :=
  (∑ j ∈ Finset.range r, d (i+j)) + 2 * d (i+r) ≤ T ∧
  T ≤ (∑ j ∈ Finset.range (r+2), d (i+j))

theorem fits_iff {d : ℕ → ℝ} {r i : ℕ} {T : ℝ} : Fits r i T d ↔
    ∃ C : ℝ, d (i+r) ≤ C ∧ C ≤ d (i+r+1) ∧
      (∑ j ∈ Finset.range (r+1), d (i+j)) + C = T := by
  unfold Fits
  rw [Finset.sum_range_succ _ (r+1), Finset.sum_range_succ _ r,
      Nat.add_assoc i r 1]
  constructor
  · intro h
    refine ⟨T - ((∑ j ∈ Finset.range r, d (i+j)) + d (i+r)), ?_, ?_, ?_⟩ <;>
      linarith only [h.1,h.2]
  · rintro ⟨C,h1,h2,h3⟩
    constructor <;> linarith only [h1,h2,h3]

variable {r N i : ℕ} {g R l ρ s : ℝ} {M : ℕ → ℝ}

theorem Parameters.g_one (p : Parameters r g R l ρ s) : 1 < g := by
  linarith only [p.hg]

theorem Parameters.g_pos (p : Parameters r g R l ρ s) : 0 < g := by
  linarith only [p.hg]

theorem Parameters.rho_pos (p : Parameters r g R l ρ s) : 0 < ρ := by
  linarith only [p.hρ]

theorem Path.monotone (b : Path N r g s ρ M) (hs : 1 ≤ s) {j : ℕ}
    (hi : i ≤ j) (hj : j ≤ N) : 1 ≤ M i ∧ M i ≤ M j := by
  have aux : ∀ n : ℕ, n ≤ N → 1 ≤ M n ∧ ∀ x ≤ n, M x ≤ M n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [b.init]
    | succ n ih =>
      intro hn
      obtain ⟨hm,hx⟩ := ih (by omega)
      have hm' : M n ≤ M (n+1) :=
        le_trans (le_mul_of_one_le_left (by linarith) hs) (b.lower n hn)
      refine ⟨hm.trans hm', fun x hxn => ?_⟩
      by_cases he : x = n+1
      · exact he ▸ le_rfl
      · exact (hx x (by omega)).trans hm'
  exact ⟨(aux i (hi.trans hj)).1, (aux j hj).2 i hi⟩

theorem Path.bounds (b : Path N r g s ρ M) (hs : 0 ≤ s) (hg : 0 ≤ g)
    {j : ℕ} (hj : i+j ≤ N) :
    s^j * M i ≤ M (i+j) ∧ M (i+j) ≤ g^j * M i := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,← Nat.add_assoc]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left h1 hs) (b.lower (i+j) hj),
      le_trans (b.upper (i+j) hj) (mul_le_mul_of_nonneg_left h2 hg)⟩

theorem Path.exact_pad (b : Path N r g s ρ M) (hi : i ≤ N)
    (hi' : N ≤ i+(r+2)) {j : ℕ} (hj : j ≤ r+2) : M (i+j) = g^j * M i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, b.last (i+j) (by omega) (by omega), ih (by omega),
        pow_succ', mul_assoc]

theorem Path.pad_cap (b : Path N r g s ρ M) (hs : 1 ≤ s) (hg : 0 ≤ g)
    (hi : i+r ≤ N) : g^r * M i ≤ ρ := by
  have hN := b.length
  have he : N-r+r = N := by omega
  have hm := (b.monotone hs (show i ≤ N-r by omega) (by omega)).2
  calc
    _ ≤ g^r * M (N-r) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = M (N-r+r) := (b.exact_pad (by omega) (by omega) (by omega)).symm
    _ = ρ := by rw [he,b.final]

theorem Path.sum_bounds (b : Path N r g s ρ M) (hs : 0 ≤ s) (hg : 0 ≤ g)
    {n : ℕ} (hn : i+n ≤ N+1) :
    geom s n * M i - (n : ℝ) * (1-l) ≤ ∑ j ∈ Finset.range n, D N ρ l M (i+j) ∧
    (∑ j ∈ Finset.range n, D N ρ l M (i+j)) ≤ geom g n * M i - (n : ℝ) * (1-l) := by
  rw [← geom_mul, ← geom_mul, ← const_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro j hj <;>
    have h := Finset.mem_range.mp hj <;>
    have h' : i+j ≤ N := by omega
  · rw [D, ite_eq_left h']
    exact sub_le_sub (b.bounds hs hg h').1 le_rfl
  · rw [D, ite_eq_left h']
    exact sub_le_sub (b.bounds hs hg h').2 le_rfl


theorem left_interior (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : i+r ≤ N) :
    (∑ j ∈ Finset.range r, D N ρ l M (i+j)) + 2 * D N ρ l M (i+r) ≤
      value g R l r * M i := by
  have hs : 0 ≤ s := by linarith only [p.hs]
  have hg := p.g_pos.le
  have h1 := (b.sum_bounds (l := l) (i := i) (n := r) hs hg (by omega)).2
  have h2 := (b.bounds hs hg hi).2
  have h3 := b.pad_cap p.hs.le hg hi
  have h4 : 0 ≤ M i := by
    have h := (b.monotone p.hs.le (le_refl i) (by omega)).1
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ ((r : ℝ)+2)*R from mul_nonneg (by positivity) p.hR.le)
  have h6 := mul_le_mul_of_nonneg_right p.hδ (show 0 ≤ g^r * M i by positivity)
  have h7 := congrArg (fun x : ℝ => ((r : ℝ)+2) * x) p.balance
  rw [show D N ρ l M (i+r) = M (i+r) - (1-l) by simp [D,hi]]
  unfold value cap loss
  linarith only [h1,h2,h5,h6,h7]

theorem Path.cross_sum (b : Path N r g s ρ M) (bal : ρ * R = 1-l)
    {h n q : ℕ} (hi : i+h = N) (hn : h+1+q = n) (hn' : n ≤ r+2) :
    (∑ j ∈ Finset.range n, D N ρ l M (i+j)) =
      geom g n * M i - ρ * (((h : ℝ)+1)*R + (q : ℝ)*(1-l)) := by
  unfold D
  rw [Finset.sum_sub_distrib, ← geom_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact b.exact_pad (by omega) (by omega) (by omega)
  · subst n
    rw [Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range (h+1), if i+j ≤ N then 1-l else ρ * (1-l)) =
        ∑ _j ∈ Finset.range (h+1), ρ * R := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ite_eq_left (by omega : i+j ≤ N), bal]
    have h2 : (∑ j ∈ Finset.range q, if i+(h+1+j) ≤ N then 1-l else ρ * (1-l)) =
        ∑ _j ∈ Finset.range q, ρ * (1-l) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ite_eq_right (by omega : ¬ i+(h+1+j) ≤ N)]
    rw [h1,h2,const_sum,const_sum,Nat.cast_succ]
    ring

theorem Path.cross_final (b : Path N r g s ρ M) {h q : ℕ}
    (hi : i+h = N) (hr : h+q = r) : g^r * M i = ρ * g^q := by
  have h1 := b.exact_pad (i := i) (j := h) (by omega) (by omega) (by omega)
  rw [hi, b.final] at h1
  rw [← hr, pow_add, h1]
  ring

theorem left_cross (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    {h q : ℕ} (hi : i+h = N) (hr : h+q = r) (hq : 0 < q) :
    (∑ j ∈ Finset.range r, D N ρ l M (i+j)) + 2 * D N ρ l M (i+r) <
      value g R l r * M i := by
  have h1 := b.cross_sum p.balance hi (show h+1+q = r+1 by omega) (by omega)
  rw [Finset.sum_range_succ, geom_succ] at h1
  have h2 : D N ρ l M (i+r) = g^r * M i - ρ * (1-l) := by
    unfold D
    rw [ite_eq_right (by omega : ¬ i+r ≤ N), b.exact_pad (by omega) (by omega) (by omega)]
  have h3 := b.cross_final hi hr
  have h4 := mul_pos p.rho_pos (join_left hr hq p.g_one.le p.hR.le p.hl' p.hδ p.small)
  have h5 := congrArg (fun x : ℝ => (g - loss r R l - 2) * x) h3
  unfold value cap
  linarith only [h1,h2,h4,h5]

theorem right_cross (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    {h q : ℕ} (hi : i+h = N) (hr : h+q = r) :
    ρ * ((q : ℝ) * ((g-(2-R-l)) + (g-1)*loss r R l)) ≤
      (∑ j ∈ Finset.range (r+2), D N ρ l M (i+j)) - value g R l r * M i := by
  have h1 := b.cross_sum p.balance hi (show h+1+(q+1) = r+2 by omega) (by omega)
  rw [Nat.cast_succ] at h1
  have h2 := congrArg (fun x : ℝ => x * M i) (value_gap g R l r)
  have h3 := congrArg (fun x : ℝ => (1 + loss r R l) * x) (b.cross_final hi hr)
  have h4 := mul_le_mul_of_nonneg_left (join_excess hr p.g_one.le p.hd.le) p.rho_pos.le
  linarith only [h1,h2,h3,h4]

theorem right_tight (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : i+r = N) :
    value g R l r * M i = ∑ j ∈ Finset.range (r+2), D N ρ l M (i+j) := by
  rw [b.cross_sum p.balance hi (show r+1+1 = r+2 by omega) (by omega)]
  have h1 := b.cross_final hi (show r+0 = r by omega)
  rw [pow_zero,mul_one] at h1
  have h2 := congrArg (fun x : ℝ => x * M i) (value_gap g R l r)
  rw [mul_assoc (1 + loss r R l), h1] at h2
  rw [Nat.cast_one]
  unfold loss at h2
  linarith only [h2]



theorem Path.M_one (b : Path N r g s ρ M) : M 1 = g := by
  simpa [b.init] using b.first 0 (by omega)

theorem Path.M_two (b : Path N r g s ρ M) : M 2 = g^2 := by
  rw [b.first 1 (by omega), b.M_one, pow_two]

theorem Parameters.margin (p : Parameters r g R l ρ s) :
    0 < (g - (2-R-l)) + (g-1)*loss r R l :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.hδ)
    (mul_pos (sub_pos.mpr p.g_one) p.hd)

theorem right_first_two (p : Parameters 0 g R l ρ s) (b : Path N 0 g s ρ M) :
    value g R l 0 * M 1 < ∑ j ∈ Finset.range (0+2), D N ρ l M (1+j) := by
  have hn := b.length
  have h := p.margin
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  unfold D
  rw [ite_eq_left (by omega : 1+0 ≤ N), ite_eq_left (by omega : 1+1 ≤ N)]
  change value g R l 0 * M 1 < M 1 - (1-l) + (M 2 - (1-l))
  rw [b.M_one, b.M_two]
  simp only [value,cap,geom,loss,pow_zero,Finset.range_zero,Finset.sum_empty,
    Nat.cast_zero] at h ⊢
  linarith only [h]

theorem interior_size (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : 1 ≤ i) (hi' : i ≤ N) (hx : r = 0 → 2 ≤ i) :
    (r : ℝ) + 2 < 7/8 * g^r * M i := by
  have hg := p.g_pos
  by_cases hr : r = 0
  · have hm := (b.monotone p.hs.le (hx hr) hi').2
    rw [b.M_two] at hm
    have hc := interior_growth p.hg (show 0 < (1 : ℕ) by decide)
    rw [hr, Nat.cast_zero, pow_zero]
    norm_num at hc
    linarith only [hm, hc]
  · have hm := (b.monotone p.hs.le hi hi').2
    rw [b.M_one] at hm
    have hc := interior_growth p.hg (show 0 < r by omega)
    rw [pow_succ, ← mul_assoc] at hc
    exact hc.trans_le (mul_le_mul_of_nonneg_left hm (by positivity))

theorem right_interior (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : 1 ≤ i) (hi' : i+r < N) :
    value g R l r * M i < ∑ j ∈ Finset.range (r+2), D N ρ l M (i+j) := by
  by_cases he : r = 0 ∧ i = 1
  · obtain ⟨rfl,rfl⟩ := he
    exact right_first_two p b
  have hs : 0 ≤ s := by linarith only [p.hs]
  have h1 := (b.sum_bounds (l := l) (i := i) (n := r+2) hs p.g_pos.le (by omega)).1
  push_cast at h1
  have h2 := interior_size p b hi (by omega) (by omega)
  have hm := (b.monotone p.hs.le (le_refl i) (by omega)).1
  have h3 := mul_le_mul_of_nonneg_right p.gap (show 0 ≤ M i by linarith only [hm])
  have h4 := mul_nonneg (show 0 ≤ (r : ℝ) + 2 by positivity) p.hl.le
  linarith only [h1,h2,h3,h4]

theorem right_strict (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : 1 ≤ i) (hi' : i ≤ N) (hneq : i+r ≠ N) :
    value g R l r * M i < ∑ j ∈ Finset.range (r+2), D N ρ l M (i+j) := by
  by_cases hx : i+r < N
  · exact right_interior p b hi hx
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le hi'
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show h ≤ r by omega)
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos p.rho_pos (mul_pos hpos p.margin))
    (right_cross p b hh.symm hq.symm))

/-- The window criterion at every start of a period, including the seam and
the two small-rank cases. The upper endpoint is reached exactly at i+r=N. -/
theorem all_windows (p : Parameters r g R l ρ s) (b : Path N r g s ρ M)
    (hi : 1 ≤ i) (hi' : i ≤ N) :
    Fits r i (value g R l r * M i) (D N ρ l M) ∧
    (value g R l r * M i = ∑ j ∈ Finset.range (r+2), D N ρ l M (i+j) ↔ i+r = N) := by
  have hl : (∑ j ∈ Finset.range r, D N ρ l M (i+j)) + 2 * D N ρ l M (i+r) ≤
      value g R l r * M i := by
    by_cases h : i+r ≤ N
    · exact left_interior p b h
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi'
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show j ≤ r by omega)
    exact (left_cross p b hj.symm hq.symm (by omega)).le
  by_cases he : i+r = N
  · exact ⟨⟨hl, (right_tight p b he).le⟩, iff_of_true (right_tight p b he) he⟩
  have hr := right_strict p b hi hi' he
  exact ⟨⟨hl,hr.le⟩, iff_of_false hr.ne he⟩


end
end Transition.Window
