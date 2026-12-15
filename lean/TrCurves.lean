import TrSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp

namespace Transition
open Filter Topology Row.Path Window Prefix
noncomputable section

def remMass (ℓ : ℕ) (x : ℝ) := 1 - 1 / geom x⁻¹ (ℓ+1)
def leastMass (ℓ : ℕ) (x : ℝ) := (x⁻¹)^ℓ / geom x⁻¹ (ℓ+1)
def ratio (ℓ : ℕ) (x : ℝ) := 2 - remMass ℓ x - leastMass ℓ x
def leftArc (ℓ r : ℕ) (x : ℝ) :=
  value (ratio ℓ x) (remMass ℓ x) (leastMass ℓ x) r
def rightArc (r : ℕ) (g : ℝ) := cap g g r

variable {ℓ r : ℕ} {a b x y g ρ : ℝ}

theorem geo_inc (n : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : geom x n ≤ geom y n :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hx hxy i

theorem geo_strict (n : ℕ) (hn : 1 < n) (hx : 0 ≤ x) (hxy : x < y) :
    geom x n < geom y n := by
  refine Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ hx hxy.le i)
    ⟨1,Finset.mem_range.mpr hn,by simpa only [pow_one]⟩

theorem geo_cont (n : ℕ) : Continuous (fun x : ℝ => geom x n) := by
  unfold geom
  fun_prop

theorem geo_pos (n : ℕ) (hx : 0 < x) : 0 < geom x (n+1) :=
  zero_lt_one.trans_le (geom_one_le (Nat.succ_pos n) hx)

theorem masses (hℓ : 0 < ℓ) (hx : 0 < x) :
    0 < remMass ℓ x ∧ remMass ℓ x < 1 / x ∧
    0 < leastMass ℓ x ∧ leastMass ℓ x ≤ remMass ℓ x ∧
    x * remMass ℓ x = 1 - leastMass ℓ x ∧
    leastMass ℓ x * geom x ℓ = remMass ℓ x ∧
    (1 < ℓ → leastMass ℓ x < remMass ℓ x) :=
  geom_bounds hℓ hx (roots hx ℓ).1 (roots hx ℓ).2

theorem rem_lt (hℓ : 0 < ℓ) (hx : 0 < x) (hxy : x < y) :
    remMass ℓ y < remMass ℓ x := by
  have hi := one_div_lt_one_div_of_lt (geo_pos ℓ (inv_pos.mpr (hx.trans hxy)))
    (geo_strict (ℓ+1) (by omega) (inv_pos.mpr (hx.trans hxy)).le
      ((inv_lt_inv₀ (hx.trans hxy) hx).mpr hxy))
  exact sub_lt_sub_left hi 1

theorem ratio_strict (hℓ : 0 < ℓ) (hx : 0 < x) (hxy : x < y) :
    ratio ℓ x < ratio ℓ y := by
  have hl : leastMass ℓ y < leastMass ℓ x := by
    unfold leastMass
    rw [(roots (hx.trans hxy) ℓ).2,(roots hx ℓ).2]
    exact one_div_lt_one_div_of_lt (geo_pos ℓ hx) (geo_strict _ (by omega) hx.le hxy)
  unfold ratio
  linarith only [rem_lt hℓ hx hxy,hl]

theorem ratio_bounds (hℓ : 0 < ℓ) (hx : 16 ≤ x) :
    15/8 < ratio ℓ x ∧ ratio ℓ x < 2 := by
  obtain ⟨rp,_,lp,h,he,_⟩ := masses hℓ (by linarith : 0 < x)
  unfold ratio
  constructor <;> nlinarith

theorem ratio_cont (ℓ : ℕ) (hx : 0 < x) : ContinuousAt (ratio ℓ) x := by
  have h := (geo_cont (ℓ+1)).continuousAt.comp (continuousAt_inv₀ hx.ne')
  have hp := (geo_pos ℓ (inv_pos.mpr hx)).ne'
  unfold ratio remMass leastMass
  exact (continuousAt_const.sub (continuousAt_const.sub
    (continuousAt_const.div h hp))).sub (((continuousAt_inv₀ hx.ne').pow ℓ).div h hp)

theorem left_formula (ℓ r : ℕ) (x : ℝ) :
    leftArc ℓ r x = geom (ratio ℓ x) r +
       (2-((r : ℝ)+2)*remMass ℓ x) * (ratio ℓ x)^r := by
  unfold leftArc value loss cap ratio
  ring

theorem left_strict (hℓ : 0 < ℓ) (hx : 16 ≤ x) (hk : (r:ℝ)+2 < x) (hxy : x < y) :
    leftArc ℓ r x < leftArc ℓ r y := by
  have hpos : 0 < x := by linarith
  have hg := ratio_strict hℓ hpos hxy
  have hr := (masses hℓ hpos).2.2.2.2.1
  have hp := (masses hℓ hpos).1
  have hl := (masses hℓ hpos).2.2.1
  have ht := rem_lt hℓ hpos hxy
  have hb : 0 < 2-((r:ℝ)+2)*remMass ℓ x := by nlinarith
  have hb' : 2-((r:ℝ)+2)*remMass ℓ x < 2-((r:ℝ)+2)*remMass ℓ y := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have hg0 : 0 < ratio ℓ x := by linarith [(ratio_bounds hℓ hx).1]
  rw [left_formula,left_formula]
  exact add_lt_add_of_le_of_lt (geo_inc _ hg0.le hg.le)
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hb' (pow_le_pow_left₀ hg0.le hg.le r)
      (by positivity) (pow_pos (hg0.trans hg) _))

theorem right_strict (r : ℕ) (hx : 0 < x) (hxy : x < y) :
    rightArc r x < rightArc r y := by
  unfold rightArc cap
  rw [←pow_succ',←pow_succ']
  exact add_lt_add_of_le_of_lt (geo_inc _ hx.le hxy.le)
    (pow_lt_pow_left₀ hxy hx.le (Nat.succ_ne_zero _))

theorem slightly_left {v : ℝ} {f : ℝ → ℝ} (hc : ContinuousAt f x)
    (hv : v < x) (h : b < a*f x) :
    ∃ z, v < z ∧ z < x ∧ b < a*f z := by
  have ht : Tendsto (fun z => a*f z) (𝓝[<] x) (𝓝 (a*f x)) :=
    (continuousAt_const.mul hc).continuousWithinAt
  have lo : ∀ᶠ z in 𝓝[<] x, v < z :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv)
  have hi : ∀ᶠ z in 𝓝[<] x, z < x := self_mem_nhdsWithin
  have inside : ∀ᶠ z in 𝓝[<] x, b < a*f z := ht.eventually (lt_mem_nhds h)
  exact (lo.and (hi.and inside)).exists

end
end Transition
