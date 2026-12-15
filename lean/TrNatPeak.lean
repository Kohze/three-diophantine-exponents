import TrNatClosure

namespace Transition.Natural
open Window Finset
noncomputable section

variable {ℓ r N s : ℕ} {a L g : ℝ} {M : ℕ → ℝ} {B T : ℕ → ℕ → ℝ}
variable {q : Row.Path (ℓ+1+(r+2))}

theorem finite_peak (per : q.Period N L) (hl : 0 < ℓ) :
    ∃ W, peak q ℓ r W ∧ ∃ t, t < N ∧
        q.M t (ℓ+1) + q.U t (ℓ+1) (r+2) = W * q.M t ℓ := by
  let f := fun t => (q.M t (ℓ+1) + q.U t (ℓ+1) (r+2)) / q.M t ℓ
  have hp (t) : 0 < q.M t ℓ := by
    cases ℓ with
    | zero => omega
    | succ i => exact q.M_pos t (by omega)
  obtain ⟨i,hi,hm⟩ := exists_max_image (range N) f (nonempty_range_iff.mpr per.length.ne')
  have he : q.M i (ℓ+1) + q.U i (ℓ+1) (r+2) = f i * q.M i ℓ :=
    (div_mul_cancel₀ _ (hp i).ne').symm
  refine ⟨f i,⟨?_,i,he⟩,i,mem_range.mp hi,he⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < N
    · exact (div_le_iff₀ (hp t)).mp (hm t (mem_range.mpr h))
    obtain ⟨u,rfl⟩ : ∃ u,t=u+N := ⟨t-N,by omega⟩
    rw [per.M_scale _ (by omega), per.U_scale _ (by omega), per.M_scale _ (by omega),
        ← mul_add, mul_left_comm (f i)]
    exact mul_le_mul_of_nonneg_left (ih u (by have := per.length; omega))
      (by linarith [per.dilation])

theorem from_rows (hl : 0 < ℓ) (rows : Rows s r ℓ g a L M B T)
    (res : lowSum ℓ (frame (ℓ+1) (r+2) (B 0) (T 0)) = remMass ℓ L)
    (ha : 1 ≤ a) : ∃ W, realized ℓ r a g W ∧ a * L ≤ W ∧ W ≤ 4 * a * (L*L) := by
  obtain ⟨p, bounds, first, _, t, ht, pe⟩ := rows.concatenate rows.length le_rfl
  have c := p.circuit rows.dilation rows.positive rows.scale (rows.b_scale ℓ (by omega))
  let q := c.path
  have per := c.period
  have hM : q.M 0 (ℓ+1) = 1 := by
    rw [c.M_eq p.length (by omega), p.start, rows.frame_low (Nat.zero_le _),rows.init]
  have hP : q.M 0 ℓ = remMass ℓ L := by
    rw [c.M_eq p.length (by omega),p.start,res]
  have hT : q.U 0 (ℓ+1) (r+2) = a := by
    rw [c.U_eq p.length le_rfl,p.start,rows.frame_high _ (Nat.zero_le _),rows.init,mul_one]
  have hmax : q.U t (ℓ+1) (r+2) = a*g*q.M t (ℓ+1) := by
    rw [c.U_eq ht le_rfl, c.M_eq ht (by omega), pe,
      rows.frame_high _ rows.length, rows.frame_low (Nat.zero_le _), rows.m_hit, mul_assoc]
  obtain ⟨W,hW,i,hi,he⟩ := finite_peak per hl
  have hL : 0 < L := by linarith [rows.dilation]
  obtain ⟨rp,ru,_,lu,bal,_⟩ := masses hl hL
  have val := hW.1 0
  change q.M 0 (ℓ+1) + q.U 0 (ℓ+1) (r+2) ≤ W*q.M 0 ℓ at val
  rw [hM,hT,hP] at val
  have wp : 0 < W := pos_of_mul_pos_left (by linarith : 0 < W * remMass ℓ L) rp.le
  refine ⟨W,⟨rows.a_pos,q,p.w,L,per,c.band le_rfl bounds,
    ⟨0,by rw [hM,hT,mul_one]⟩,⟨t,hmax⟩,hW⟩,?_,?_⟩
  · have u := mul_le_mul_of_nonneg_left ru.le wp.le
    rw [← mul_div_assoc,mul_one] at u
    exact (le_div_iff₀ hL).mp (by linarith)
  · have h1 := q.M_mono hi.le (ℓ+1)
    have h2 := q.U_mono hi.le (ℓ+1) (r+2)
    have h3 := q.M_mono (Nat.zero_le i) ℓ
    have sc := per.M_scale 0 (show ℓ+1 ≤ ℓ+1+(r+2) by omega)
    have sc' := per.U_scale 0 (m:=ℓ+1) (i:=r+2) le_rfl
    simp only [Nat.zero_add] at sc sc'
    change q.M p.w (ℓ+1) = L*q.M 0 (ℓ+1) at sc
    change q.U p.w (ℓ+1) (r+2) = L*q.U 0 (ℓ+1) (r+2) at sc'
    rw [hM] at sc
    rw [hT] at sc'
    rw [hP] at h3
    have hb : W * remMass ℓ L ≤ 2*a*L := by
      change q.M i (ℓ+1) + q.U i (ℓ+1) (r+2) = W*q.M i ℓ at he
      nlinarith [mul_le_mul_of_nonneg_left h3 wp.le]
    have hr : 1 ≤ 2*(L * remMass ℓ L) := by
      nlinarith [rows.dilation]
    linarith only [mul_le_mul_of_nonneg_left hr wp.le, mul_le_mul_of_nonneg_right hb hL.le]

end
end Transition.Natural
