import TrRowBlock

/-!
# Selection in periodic paths

No rank occurrence, selected start or predecessor is assumed. A positive
dilation forces all ranks to move. The last move above the specified cut
determines the required earlier run, and its entire gap is below that cut.
-/

namespace Transition.Row.Path

open Finset

variable {n N m d i s e t h ℓ : ℕ} {L : ℝ} {q : Path n}

theorem last_in (P : ℕ → Prop) (hit : i ≤ t) (hi : P i) :
    ∃ v, i ≤ v ∧ v ≤ t ∧ P v ∧ ∀ w, v < w → w ≤ t → ¬P w := by
  induction t, hit using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, hi, fun _ _ _ => by omega⟩
  | succ t ht ih =>
    by_cases h : P (t+1)
    · exact ⟨t+1, by omega, le_rfl, h, fun _ _ _ => by omega⟩
    · obtain ⟨v, hv, hvt, hp, hn⟩ := ih
      refine ⟨v, hv, by omega, hp, ?_⟩
      intro w hw hwt
      by_cases hw' : w = t+1
      · exact hw' ▸ h
      exact hn w hw (by omega)

theorem first_in (P : ℕ → Prop) (hit : i ≤ t) (ht : P t) :
    ∃ v, i ≤ v ∧ v ≤ t ∧ P v ∧ ∀ w, i ≤ w → w < v → ¬P w := by
  classical
  have hex : ∃ v, i ≤ v ∧ P v := ⟨t, hit, ht⟩
  obtain ⟨hi, hp⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hi, Nat.find_min' hex ⟨hit, ht⟩, hp, fun w hw hwl h =>
    Nat.find_min hex hwl ⟨hw, h⟩⟩

namespace Period

variable (per : q.Period N L)
include per

theorem U_scale (t : ℕ) (hi : m+i ≤ n) : q.U (t+N) m i = L*q.U t m i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [q.U_succ, q.U_succ, mul_add, per.scale _ _ (by omega), ih (by omega)]

theorem M_scale (t : ℕ) (hi : i ≤ n) : q.M (t+N) i = L*q.M t i :=
  per.U_scale _ (by omega)

theorem shift (b : ℕ) :
    ∃ d, b ≤ d ∧ (∀ t, q.j (t+d) = q.j t) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t i, i < n → q.X (t+d) i = c * q.X t i := by
  induction b with
  | zero => exact ⟨0, le_rfl, fun _ => rfl, 1, one_pos, fun _ _ _ => (one_mul _).symm⟩
  | succ b ih =>
    obtain ⟨d, hd, hj, c, hc, hx⟩ := ih
    have hn := per.length
    refine ⟨d+N, by omega, ?_, L*c, mul_pos (lt_trans zero_lt_one per.dilation) hc, ?_⟩
    · intro t
      rw [← Nat.add_assoc, per.move, hj]
    · intro t i hi
      rw [← Nat.add_assoc, per.scale _ _ hi, hx _ _ hi, mul_assoc]

/-- Every consecutive interval of one period contains a move of each rank. -/
theorem moves (s : ℕ) (hi : i < n) :
    ∃ v, s ≤ v ∧ v < s+N ∧ q.j v = i := by
  by_contra! h
  have he := q.frozen (show s ≤ s+N by omega) (i := i) fun v hv hvt =>
    (h v hv hvt).symm
  rw [per.scale _ _ hi] at he
  exact (ne_of_gt (lt_mul_of_one_lt_left (q.pos s i hi) per.dilation)) he

/-- The predecessor can be found within two periods with no negative indexing. -/
theorem prev (hm : 0 < m) (hd : m+d < n) (ht : q.Start m t) (htN : 2*N ≤ t) :
    ∃ s e, t ≤ s + 2*N ∧ q.Link m d s e t := by
  obtain ⟨l, hl, hlt, hl'⟩ := per.moves (t-2*N) (i := 0) (by omega)
  obtain ⟨v, hv, hvt, hv'⟩ := per.moves (t-N) hd
  obtain ⟨u, hvu, hut, hu, last⟩ :=
    last_in (fun i => m+d ≤ q.j i) (show v ≤ t by omega) (by omega)
  have ht' := ht.1
  have hut' : u < t := by
    by_contra! h
    have he : u = t := by omega
    subst u
    omega
  obtain ⟨s, hls, hsu, hs, left⟩ :=
    last_in (fun i => q.j i < m) (show l ≤ u by omega) (by omega)
  have hsu' : s < u := by
    by_contra! h
    have he : s = u := by omega
    subst s
    omega
  obtain ⟨e, hue, het, he, right⟩ :=
    first_in (fun i => q.j i < m) (show u+1 ≤ t by omega) ht'
  refine ⟨s, e, by omega, ⟨hs, le_of_not_gt (left (s+1) (by omega) hsu')⟩,
    ?_, ⟨u, hsu', hue, hu⟩, he, het, ?_⟩
  · intro j hj hje
    rcases le_or_gt j u with h|h
    · exact le_of_not_gt (left j hj h)
    exact le_of_not_gt (right j h hje)
  · intro j hj hjt
    exact lt_of_not_ge (last j (by omega) hjt)

end Period

theorem Start.translate (hs : q.Start m s) (per : q.Period N L) : q.Start m (s+N) := by
  unfold Start
  rw [show s+N+1 = s+1+N by omega, per.move, per.move]
  exact hs

theorem Link.translate (b : q.Link m d s e t) (per : q.Period N L) :
    q.Link m d (s+N) (e+N) (t+N) := by
  obtain ⟨u, hsu, hue, hu⟩ := b.hit
  refine ⟨b.start.translate per, ?_, ⟨u+N, by omega, by omega, by rw [per.move]; exact hu⟩,
    by rw [per.move]; exact b.stop, Nat.add_le_add_right b.bound _, ?_⟩
  · intro v hv hve
    have h := b.top (v-N) (by omega) (by omega)
    rwa [← per.move (v-N), Nat.sub_add_cancel (by omega)] at h
  · intro v hv hvt
    have h := b.gap (v-N) (by omega) (by omega)
    rwa [← per.move (v-N), Nat.sub_add_cancel (by omega)] at h

theorem Block.translate (b : q.Block ℓ s e t h) (per : q.Period N L) :
    q.Block ℓ (s+N) (e+N) (t+N) h := by
  obtain ⟨u, hsu, hut, hu⟩ := b.attained
  refine ⟨b.toLink.translate per, b.next.translate per, ?_,
    ⟨u+N, by omega, by omega, by rw [per.move]; exact hu⟩⟩
  intro v hv hvt
  have z := b.minimum (v-N) (by omega) (by omega)
  rwa [← per.move (v-N), Nat.sub_add_cancel (by omega)] at z

/-- The one-period bound relies on ending at a bottom move. If its index
were strictly between `s+N` and `e+N`, it would itself be a top move. -/
theorem Link.length (b : q.Link m d s e t) (per : q.Period N L) (ht : q.j t < m) :
    t ≤ s+N := by
  have he : e ≤ s+N := by
    by_contra! h
    have hn := per.length
    have hv := b.top (s+N) (by omega) h
    rw [per.move] at hv
    exact (not_lt_of_ge hv) b.start.1
  by_contra! h
  have h' : e+N ≤ t := le_of_not_gt fun hte =>
    (not_lt_of_ge ((b.translate per).top t h hte)) ht
  obtain ⟨u, hsu, hue, hu⟩ := (b.translate per).hit
  exact (not_lt_of_ge hu) (b.gap _ (by omega) (by omega))

theorem Block.residual_cap (b : q.Block ℓ s e t h) (per : q.Period N L) :
    q.M (t+1) ℓ ≤ L*q.M (s+1) ℓ := by
  have ht := b.length per b.next.1
  have hn := b.start.dim
  rw [← per.M_scale (s+1) (show ℓ ≤ n by omega)]
  exact q.M_mono (by omega) _

/-- A start is selected if it reaches at least the second top rank before
the next bottom move. There is no assumption on that next bottom move. -/
def Selected (q : Path n) (ℓ s : ℕ) : Prop :=
  q.Start (ℓ+1) s ∧ ∃ u, s < u ∧ ℓ+2 ≤ q.j u ∧
    ∀ v, s < v → v ≤ u → ℓ+1 ≤ q.j v

theorem Link.selected (b : q.Link (ℓ+1) 1 s e t) : q.Selected ℓ s := by
  obtain ⟨u, hsu, hue, hu⟩ := b.hit
  exact ⟨b.start, u, hsu, hu, fun v hv hvu => b.top _ hv (hvu.trans_lt hue)⟩

theorem Link.block (b : q.Link (ℓ+1) 1 s e t) (ht : q.Start (ℓ+1) t) :
    ∃ h, q.Block ℓ s e t h := by
  classical
  have hex : ∃ h, ∃ v, s < v ∧ v ≤ t ∧ q.j v = h :=
    ⟨_, t, b.lt.trans_le b.bound, le_rfl, rfl⟩
  exact ⟨Nat.find hex, b, ht, fun v hv hvt =>
    Nat.find_min' hex ⟨v, hv, hvt, rfl⟩, Nat.find_spec hex⟩

namespace Period

variable (per : q.Period N L)
include per

theorem after {v : ℕ} (hd : ℓ+2 < n) (hv : q.j v < ℓ+1) :
    ∃ t, v ≤ t ∧ q.Selected ℓ t ∧ ∀ w, v ≤ w → w ≤ t → q.j w < ℓ+2 := by
  obtain ⟨z, hvz, _, hz⟩ := per.moves v hd
  obtain ⟨u, hvu, _, hu, first⟩ :=
    first_in (fun i => ℓ+2 ≤ q.j i) hvz hz.ge
  obtain ⟨t, hvt, htu, ht, last⟩ :=
    last_in (fun i => q.j i < ℓ+1) hvu hv
  have htu' : t < u := by
    by_contra! h
    have he : t = u := by omega
    subst t
    omega
  exact ⟨t, hvt, ⟨⟨ht, le_of_not_gt (last (t+1) (by omega) htu')⟩,
    ⟨u, htu', hu, fun w hw hwu => le_of_not_gt (last _ hw hwu)⟩⟩,
    fun w hw hwt => lt_of_not_ge (first _ hw (hwt.trans_lt htu'))⟩

/-- A bottom move belongs to a block bounded by selected starts. -/
theorem around {v : ℕ} (hd : ℓ+2 < n) (hv : q.j v < ℓ+1) (hvN : 2*N ≤ v) :
    ∃ s e t h, s < v ∧ v ≤ t ∧ q.Block ℓ s e t h ∧ q.Selected ℓ t := by
  obtain ⟨t, hvt, ht, first⟩ := per.after hd hv
  obtain ⟨s, e, _, b⟩ :=
    per.prev (m := ℓ+1) (d := 1) (by omega) hd ht.1 (hvN.trans hvt)
  obtain ⟨h, hb⟩ := b.block ht.1
  obtain ⟨u, hsu, hue, hu⟩ := b.hit
  have huv : u < v := lt_of_not_ge fun hvu =>
    (not_lt_of_ge hu) (first _ hvu (hue.le.trans b.bound))
  exact ⟨s, e, t, h, hsu.trans huv, hvt, hb, ht⟩

theorem deep (hl : 0 < ℓ) (hd : ℓ+2 < n) (b : ℕ) :
    ∃ s e t, b ≤ s ∧ q.Block ℓ s e t 0 := by
  obtain ⟨v, hv, _, hv'⟩ := per.moves (b+2*N) (i := 0) (by omega)
  obtain ⟨s,e,t,h,hsv,hvt,hb,_⟩ :=
    per.around (v := v) hd (by omega) (by omega)
  have ht := hb.length per hb.next.1
  have hmin := hb.minimum v hsv hvt
  have h0 : h = 0 := by omega
  subst h
  exact ⟨s, e, t, by omega, hb⟩

end Period

end Transition.Row.Path
