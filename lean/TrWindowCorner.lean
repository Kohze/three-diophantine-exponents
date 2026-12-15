import TrCurves
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Tangents at the transition. The signed local parameter z is g−2 on
the high side and −(1+𝟙_{e=1})/ρ on the low side, with e = m−1.
Both quotient derivatives at zero are one in this parameter. -/

namespace Transition.Window.Corner
open Filter Topology

noncomputable section

variable {e r : ℕ}

def flag (e : ℕ) : ℝ := if e = 1 then 1 else 0
def weight (e : ℕ) : ℝ := 1 + flag e
def t (e : ℕ) (z : ℝ) : ℝ := -z / weight e
def lowG (e : ℕ) (z : ℝ) : ℝ := ratio e (t e z)⁻¹
def lowA (e r : ℕ) (z : ℝ) : ℝ := leftArc e r (t e z)⁻¹
def lowB (e r : ℕ) (z : ℝ) : ℝ := lowG e z * lowA e r z
def highA (r : ℕ) (z : ℝ) : ℝ := rightArc r (2+z)
def highB (r : ℕ) (z : ℝ) : ℝ := (2+z) * highA r z

def seam (r : ℕ) : ℝ := 3 * 2^r - 1
def highSpeed (r : ℕ) : ℝ := 1 + 3/2 * (r:ℝ) * 2^r
def extra (e r : ℕ) : ℝ := ((r:ℝ)+1-flag e) / weight e * 2^r
def lowSpeed (e r : ℕ) : ℝ := highSpeed r + extra e r

theorem weight_pos (e : ℕ) : 0 < weight e := by
  unfold weight flag
  split <;> norm_num

theorem extra_formula (e r : ℕ) :
    extra e r = if e = 1 then (r:ℝ)/2 * 2^r else ((r:ℝ)+1)*2^r := by
  unfold extra weight flag
  split <;> ring

theorem extra_pos (hne : 0 < r ∨ 1 < e) : 0 < extra e r := by
  rw [extra_formula]
  split
  · have hr : 0 < r := by omega
    positivity
  · positivity

theorem seam_pos (r : ℕ) : 0 < seam r := by
  unfold seam
  linarith only [one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2)]

theorem highSpeed_pos (r : ℕ) : 0 < highSpeed r := by
  unfold highSpeed
  positivity

theorem lowSpeed_pos (e r : ℕ) : 0 < lowSpeed e r := by
  unfold lowSpeed
  rw [extra_formula]
  split <;> exact add_pos_of_pos_of_nonneg (highSpeed_pos r) (by positivity)

theorem low_high (hne : 0 < r ∨ 1 < e) : highSpeed r < lowSpeed e r :=
  lt_add_of_pos_right _ (extra_pos hne)

theorem low_param (e r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    lowA e r (-weight e / ρ) = leftArc e r ρ ∧
    lowB e r (-weight e / ρ) = ratio e ρ * leftArc e r ρ := by
  have hw := weight_pos e
  have he : (t e (-weight e / ρ))⁻¹ = ρ := by
    unfold t
    field_simp
  simp [lowA,lowB,lowG,he]

theorem geom_zero (he : 0 < e) : geom 0 e = 1 := by
  cases e with
  | zero => omega
  | succ e => simp [Prefix.geom_head]

theorem high_zero (r : ℕ) : highA r 0 = seam r := by
  have h := geom_sub 2 r
  unfold highA rightArc cap seam
  rw [add_zero]
  linarith only [h]

theorem mass_zero (he : 0 < e) :
    remMass e 0 = 0 ∧ leastMass e 0 = 0 ∧ ratio e 0 = 2 := by
  simp [ratio,remMass,leastMass,geom_zero (Nat.succ_pos e),zero_pow he.ne']

theorem low_zero (he : 0 < e) (r : ℕ) :
    lowG e 0 = 2 ∧ lowA e r 0 = seam r ∧ lowB e r 0 = 2 * seam r := by
  obtain ⟨hr,hl,hg⟩ := mass_zero he
  have ha : leftArc e r 0 = seam r := by
    rw [left_formula,hr,hg,← high_zero]
    simp [highA,rightArc,cap]
  simp [lowG,lowA,lowB,t,hg,ha]

theorem pow_d_two (r : ℕ) :
    HasDerivAt (fun x : ℝ => x^r) ((r:ℝ)/2*2^r) 2 := by
  apply (hasDerivAt_pow r (2:ℝ)).congr_deriv
  cases r with
  | zero => simp
  | succ r =>
    rw [pow_succ, Nat.add_sub_cancel]
    ring

theorem geom_d_two (r : ℕ) :
    HasDerivAt (fun x : ℝ => geom x r) (1 + ((r:ℝ)/2-1)*2^r) 2 := by
  induction r with
  | zero => simpa [geom] using (hasDerivAt_const (2:ℝ) (0:ℝ))
  | succ r ih =>
    simp only [geom_succ]
    apply (ih.fun_add (pow_d_two r)).congr_deriv
    rw [Nat.cast_succ,pow_succ]
    ring

theorem right_deriv (r : ℕ) : HasDerivAt (rightArc r) (highSpeed r) 2 := by
  unfold rightArc cap
  apply ((geom_d_two r).fun_add ((hasDerivAt_id' (2:ℝ)).fun_mul (pow_d_two r))).congr_deriv
  unfold highSpeed
  ring

theorem high_deriv (r : ℕ) : HasDerivAt (highA r) (highSpeed r) 0 := by
  have h : HasDerivAt (rightArc r) (highSpeed r) ((2:ℝ)+0) := by
    rw [add_zero]
    exact right_deriv r
  exact (h.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 2)).congr_deriv (mul_one _)

theorem geom_d_zero (he : 0 < e) :
    HasDerivAt (fun x : ℝ => geom x (e+1)) 1 0 := by
  have hd : DifferentiableAt ℝ (fun x : ℝ => geom x e) 0 := by
    unfold geom
    fun_prop
  simp only [Prefix.geom_head]
  apply (((hasDerivAt_id' (0:ℝ)).fun_mul hd.hasDerivAt).const_add 1).congr_deriv
  simp [geom_zero he]

theorem pow_d_zero (he : 0 < e) : HasDerivAt (fun x : ℝ => x^e) (flag e) 0 := by
  apply (hasDerivAt_pow e (0:ℝ)).congr_deriv
  by_cases h : e=1
  · simp [flag,h]
  · simp [flag,h,zero_pow (show e-1 ≠ 0 by omega)]

theorem rem_d_zero (he : 0 < e) :
    HasDerivAt (fun x : ℝ => remMass e x⁻¹) 1 0 := by
  have h := geom_zero (Nat.succ_pos e)
  simp only [remMass, inv_inv]
  apply (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div (geom_d_zero he)
    (show geom 0 (e+1) ≠ 0 by simp [h])).const_sub 1).congr_deriv
  simp [h]

theorem least_d_zero (he : 0 < e) :
    HasDerivAt (fun x : ℝ => leastMass e x⁻¹) (flag e) 0 := by
  have h := geom_zero (Nat.succ_pos e)
  simp only [leastMass, inv_inv]
  apply ((pow_d_zero he).fun_div (geom_d_zero he)
    (show geom 0 (e+1) ≠ 0 by simp [h])).congr_deriv
  simp [h,zero_pow he.ne']

theorem ratio_d_zero (he : 0 < e) :
    HasDerivAt (fun x : ℝ => ratio e x⁻¹) (-weight e) 0 := by
  apply (((rem_d_zero he).const_sub 2).fun_sub (least_d_zero he)).congr_deriv
  unfold weight
  ring

theorem loss_d_zero (he : 0 < e) (r : ℕ) :
    HasDerivAt (fun x : ℝ => loss r (remMass e x⁻¹) (leastMass e x⁻¹))
      ((r:ℝ)+1-flag e) 0 := by
  apply (((rem_d_zero he).const_mul ((r:ℝ)+1)).fun_sub (least_d_zero he)).congr_deriv
  ring

theorem t_deriv (e : ℕ) : HasDerivAt (t e) (-1/weight e) 0 :=
  (hasDerivAt_id' (0:ℝ)).neg.div_const (weight e)

theorem lowG_deriv (he : 0 < e) : HasDerivAt (lowG e) 1 0 := by
  apply ((ratio_d_zero he).comp_of_eq 0 (t_deriv e) (by simp [t])).congr_deriv
  have hw := weight_pos e
  field_simp

theorem low_deriv (he : 0 < e) (r : ℕ) : HasDerivAt (lowA e r) (lowSpeed e r) 0 := by
  let L := fun z : ℝ => loss r (remMass e (t e z)⁻¹) (leastMass e (t e z)⁻¹)
  have heq : lowA e r = fun z => rightArc r (lowG e z) - L z * (lowG e z)^r := by
    funext z
    unfold lowA leftArc value rightArc cap L lowG
    ring
  have hL : HasDerivAt L (((r:ℝ)+1-flag e)*(-1/weight e)) 0 :=
    (loss_d_zero he r).comp_of_eq 0 (t_deriv e) (by simp [t])
  have hL0 : L 0 = 0 := by
    obtain ⟨hr,hl,_⟩ := mass_zero he
    simp [L,t,hr,hl,loss]
  have hg := lowG_deriv he
  have hg0 := (low_zero he r).1
  have ha := (right_deriv r).comp_of_eq 0 hg hg0.symm
  rw [heq]
  apply (ha.fun_sub (hL.fun_mul (hg.pow r))).congr_deriv
  simp only [Pi.pow_apply,hg0,hL0]
  unfold lowSpeed extra
  ring

theorem highB_deriv (r : ℕ) :
    HasDerivAt (highB r) (seam r + 2 * highSpeed r) 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).const_add 2).fun_mul (high_deriv r)).congr_deriv
  rw [high_zero]
  ring

theorem lowB_deriv (he : 0 < e) (r : ℕ) :
    HasDerivAt (lowB e r) (seam r + 2 * lowSpeed e r) 0 := by
  apply ((lowG_deriv he).fun_mul (low_deriv he r)).congr_deriv
  rw [(low_zero he r).1, (low_zero he r).2.1]
  ring

theorem slopes_ne (hne : 0 < r ∨ 1 < e) :
    2 + seam r / lowSpeed e r < 2 + seam r / highSpeed r :=
  add_lt_add_right (div_lt_div_of_pos_left (seam_pos r) (highSpeed_pos r) (low_high hne)) _


/-- Ratios of the two tangent coordinates in a regular parametrization. -/
theorem tangent {A B : ℝ → ℝ} {a v : ℝ} (ha : A 0 = a) (hb : B 0 = 2*a)
    (hv : 0 < v) (da : HasDerivAt A v 0) (db : HasDerivAt B (a+2*v) 0) :
    Tendsto (fun z => (B z - 2*a) / (A z - a)) (𝓝[≠] 0) (𝓝 (2 + a/v)) := by
  have hd := (hasDerivAt_iff_tendsto_slope.mp db).div
    (hasDerivAt_iff_tendsto_slope.mp da) hv.ne'
  rw [show (a+2*v)/v = 2+a/v by field_simp; ring] at hd
  apply hd.congr'
  have hn : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn] with z hz
  rw [Pi.div_apply,slope_def_field,slope_def_field,sub_zero,
      div_div_div_cancel_right₀ hz,hb,ha]

/-- The left and right secant slopes converge to distinct numbers. -/
theorem corner (he : 0 < e) (hne : 0 < r ∨ 1 < e) :
    Tendsto (fun z => (lowB e r z - 2*seam r)/(lowA e r z - seam r))
      (𝓝[<] 0) (𝓝 (2 + seam r / lowSpeed e r)) ∧
    Tendsto (fun z => (highB r z - 2*seam r)/(highA r z - seam r))
      (𝓝[>] 0) (𝓝 (2 + seam r / highSpeed r)) ∧
    2 + seam r / lowSpeed e r < 2 + seam r / highSpeed r := by
  obtain ⟨_,ha,hb⟩ := low_zero he r
  have hh : highB r 0 = 2*seam r := by simp [highB,high_zero]
  exact ⟨(tangent ha hb (lowSpeed_pos e r) (low_deriv he r) (lowB_deriv he r)).mono_left
    (nhdsLT_le_nhdsNE 0), (tangent (high_zero r) hh (highSpeed_pos r) (high_deriv r)
      (highB_deriv r)).mono_left (nhdsGT_le_nhdsNE 0), slopes_ne hne⟩


/-- The inverse image argument only needs continuity and a positive
derivative at the endpoint. No differentiability of an inverse is assumed. -/
theorem cover_left {A : ℝ → ℝ} {v : ℝ} (hc : ∀ x ≤ 0, ContinuousAt A x)
    (hv : 0 < v) (hd : HasDerivAt A v 0) : 𝓝[<] (A 0) ≤ map A (𝓝[<] 0) := by
  intro U hU
  obtain ⟨z,hz,hU'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (mem_map.mp hU)
  have hlo : ∀ᶠ x in 𝓝[<] (0:ℝ), z < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)
  have hhi : ∀ᶠ x in 𝓝[<] (0:ℝ), x < 0 := self_mem_nhdsWithin
  have hs : ∀ᶠ x in 𝓝[<] (0:ℝ), 0 < slope A 0 x :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 0)).eventually
      (lt_mem_nhds hv)
  obtain ⟨x,hx,hx',hs'⟩ := (hlo.and (hhi.and hs)).exists
  have hax : A x < A 0 := by
    rw [slope_def_field,sub_zero] at hs'
    linarith only [(lt_div_iff_of_neg hx').mp hs']
  refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨A x,hax,?_⟩
  intro y hy
  have hcc : ContinuousOn A (Set.Icc x 0) := fun u hu => (hc u hu.2).continuousWithinAt
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc hx'.le hcc (Set.Ioo_subset_Icc_self hy)
  have hu0 : u < 0 := lt_of_le_of_ne hu.2 (by
    intro he
    rw [he] at heu
    exact hy.2.ne heu.symm)
  rw [← heu]
  exact hU' ⟨hx.trans_le hu.1,hu0⟩

theorem cover_right {A : ℝ → ℝ} {v : ℝ} (hc : ∀ x ≥ 0, ContinuousAt A x)
    (hv : 0 < v) (hd : HasDerivAt A v 0) : 𝓝[>] (A 0) ≤ map A (𝓝[>] 0) := by
  intro U hU
  obtain ⟨z,hz,hU'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_map.mp hU)
  have hlo : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hhi : ∀ᶠ x in 𝓝[>] (0:ℝ), x < z :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < slope A 0 x :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (lt_mem_nhds hv)
  obtain ⟨x,hx,hx',hs'⟩ := (hlo.and (hhi.and hs)).exists
  have hax : A 0 < A x := by
    rw [slope_def_field,sub_zero] at hs'
    linarith only [(lt_div_iff₀ hx).mp hs']
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨A x,hax,?_⟩
  intro y hy
  have hcc : ContinuousOn A (Set.Icc 0 x) := fun u hu => (hc u hu.1).continuousWithinAt
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc hx.le hcc (Set.Ioo_subset_Icc_self hy)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
    intro he
    rw [← he] at heu
    exact hy.1.ne heu)
  rw [← heu]
  exact hU' ⟨hu0,hu.2.trans_lt hx'⟩

theorem low_cont (he : 0 < e) (r : ℕ) {z : ℝ} (hz : z ≤ 0) :
    ContinuousAt (lowA e r) z := by
  rcases hz.eq_or_lt with h|h
  · subst z
    exact (low_deriv he r).continuousAt
  have hp : 0 < t e z := div_pos (neg_pos.mpr h) (weight_pos e)
  have hn := (geo_pos e hp).ne'
  have ht : Continuous (t e) := by unfold t; fun_prop
  have hg : Continuous (fun x => geom (t e x) (e+1)) :=
    (geo_cont (e+1)).comp ht
  have hr : ContinuousAt (fun x => remMass e (t e x)⁻¹) z := by
    simp only [remMass,inv_inv]
    exact continuousAt_const.sub (continuousAt_const.div hg.continuousAt hn)
  have hl : ContinuousAt (fun x => leastMass e (t e x)⁻¹) z := by
    simp only [leastMass,inv_inv]
    exact (ht.continuousAt.pow e).div hg.continuousAt hn
  have hq : ContinuousAt (lowG e) z := (continuousAt_const.sub hr).sub hl
  have ha : ContinuousAt (fun x => geom (lowG e x) r) z :=
    (geo_cont r).continuousAt.comp hq
  exact ha.add ((hq.sub ((continuousAt_const.mul hr).sub hl)).mul (hq.pow r))

theorem high_cont (r : ℕ) : Continuous (highA r) := by
  unfold highA rightArc cap geom
  fun_prop

theorem tends_to_infty (e : ℕ) :
    Tendsto (fun z => (t e z)⁻¹) (𝓝[<] 0) atTop := by
  have ht : Tendsto (t e) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (t_deriv e).continuousAt.continuousWithinAt (s := Set.Iio 0)
      rw [ContinuousWithinAt,show t e 0 = 0 by simp [t]] at h
      exact h
    · have hn : ∀ᶠ z : ℝ in 𝓝[<] 0, z < 0 := self_mem_nhdsWithin
      filter_upwards [hn] with z hz
      exact div_pos (neg_pos.mpr hz) (weight_pos e)
  exact tendsto_inv_nhdsGT_zero.comp ht

/-- Any function containing the two indicated arcs has the following
one-sided derivatives at the common endpoint. -/
theorem graph (he : 0 < e) (hne : 0 < r ∨ 1 < e) (F : ℝ → ℝ)
    (hl : ∀ᶠ ρ in atTop, F (leftArc e r ρ) = ratio e ρ * leftArc e r ρ)
    (hr : ∀ g, 2 ≤ g → F (rightArc r g) = g * rightArc r g) :
    HasDerivWithinAt F (2 + seam r / lowSpeed e r) (Set.Iio (seam r)) (seam r) ∧
    HasDerivWithinAt F (2 + seam r / highSpeed r) (Set.Ioi (seam r)) (seam r) ∧
    2 + seam r / lowSpeed e r < 2 + seam r / highSpeed r ∧
    ¬ DifferentiableAt ℝ F (seam r) := by
  have ha : rightArc r 2 = seam r := by simpa [highA] using high_zero r
  have h0 := hr 2 le_rfl
  rw [ha] at h0
  obtain ⟨hl',hr',hne'⟩ := corner he hne
  have hL : HasDerivWithinAt F (2 + seam r / lowSpeed e r) (Set.Iio (seam r)) (seam r) := by
    have hc := cover_left (fun _ hz => low_cont he r hz) (lowSpeed_pos e r) (low_deriv he r)
    rw [(low_zero he r).2.1] at hc
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    apply Tendsto.mono_left _ ((nhdsWithin_mono _ Set.sdiff_subset).trans hc)
    apply tendsto_map'_iff.mpr
    apply hl'.congr'
    filter_upwards [(tends_to_infty e).eventually hl] with z hz
    have h : F (lowA e r z) = lowB e r z := hz
    rw [Function.comp_apply,slope_def_field,h,h0]
  have hR : HasDerivWithinAt F (2 + seam r / highSpeed r) (Set.Ioi (seam r)) (seam r) := by
    have hc := cover_right (fun _ _ => (high_cont r).continuousAt)
      (highSpeed_pos r) (high_deriv r)
    rw [high_zero] at hc
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    apply Tendsto.mono_left _ ((nhdsWithin_mono _ Set.sdiff_subset).trans hc)
    apply tendsto_map'_iff.mpr
    apply hr'.congr'
    have hz : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
    filter_upwards [hz] with z hz'
    have h : F (highA r z) = highB r z := hr (2+z) (by linarith)
    rw [Function.comp_apply,slope_def_field,h,h0]
  refine ⟨hL,hR,hne',?_⟩
  intro hd
  apply hne'.ne
  have h1 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (seam r))
  have h2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (seam r))
  rw [hL.derivWithin (uniqueDiffWithinAt_Iio (seam r))] at h1
  rw [hR.derivWithin (uniqueDiffWithinAt_Ioi (seam r))] at h2
  exact h1.trans h2.symm

end
end Transition.Window.Corner
