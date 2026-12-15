import TrInterlaceWalk

/-!
# An interlaced change of a consecutive group of ranks

The first pass raises the lowest entry through all higher ranks. A second,
descending pass spends any excess of the destination list over the shifted
list. Every use of Walk.one omits zero-length moves.
-/

namespace Transition.Window.Walk

noncomputable section

variable {n a b : ℕ} {I : ℕ → Prop} {x y : ℕ → ℝ}

private def mix (x y : ℕ → ℝ) (i j : ℕ) : ℝ := if j < i then y j else x j

private theorem mix_edge (x y : ℕ → ℝ) (i : ℕ) :
    mix x y i i = x i := ite_eq_right (lt_irrefl _)

private theorem mix_next (x y : ℕ → ℝ) (i : ℕ) :
    mix x y (i+1) i = y i := ite_eq_left (Nat.lt_succ_self _)

private theorem mix_other (x y : ℕ → ℝ) (i j : ℕ) (h : j ≠ i) :
    mix x y (i+1) j = mix x y i j := by
  by_cases h' : j < i
  · rw [mix, mix, ite_eq_left h', ite_eq_left (by omega)]
  · rw [mix, mix, ite_eq_right h', ite_eq_right (by omega)]

private theorem mix_start (x y : ℕ → ℝ) (a : ℕ)
    (lo : ∀ i, i < a → y i = x i) : mix x y a = x := by
  funext i
  by_cases h : i < a
  · rw [mix, ite_eq_left h, lo i h]
  · exact ite_eq_right h

/-- Replace rank a by an entry at the upper end of the segment, moving
through consecutive ties and leaving the intervening ranks shifted down. -/
theorem upward (ox : Sorted n x) (oy : Sorted n y)
    (hab : a ≤ b) (hb : b < n) (allowed : ∀ i, a ≤ i → i ≤ b → I i)
    (lo : ∀ i, i < a → y i = x i) (hi : ∀ i, b < i → y i = x i)
    (shift : ∀ i, a ≤ i → i < b → y i = x (i+1)) (last : x b ≤ y b) :
    Walk n I x (x a) y (y b) := by
  have ord : ∀ t, t ≤ b → Sorted n (mix x y t) := by
    intro t ht i j hij hj
    by_cases h : j < t
    · rw [mix, mix, ite_eq_left h, ite_eq_left (by omega)]
      exact oy i j hij hj
    rw [show mix x y t j = x j from ite_eq_right h]
    by_cases ha : i < t
    · rw [mix, ite_eq_left ha]
      by_cases h₀ : i < a
      · rw [lo i h₀]
        exact ox i j hij hj
      · rw [shift i (by omega) (by omega)]
        exact ox (i+1) j (by omega) hj
    · rw [mix, ite_eq_right ha]
      exact ox i j hij hj
  have walk : ∀ t, a ≤ t → t ≤ b → Walk n I x (x a) (mix x y t) (x t) := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base =>
      intro _
      rw [mix_start x y a lo]
      exact .nil ox le_rfl
    | succ t hat ih =>
      intro ht
      apply (ih (by omega)).append
      apply one (ord t (by omega)) (ord _ ht) (by omega : t < n) (allowed t hat (by omega))
        (mix_other x y t)
      · rw [mix_edge, mix_next, shift t hat ht]
        exact ox _ _ (by omega) (by omega)
      · exact (mix_edge _ _ _).le
      · rw [mix_next, shift t hat ht]
  apply (walk b hab le_rfl).append
  apply one (ord b le_rfl) oy hb (allowed b hab le_rfl)
  · intro j hj
    by_cases h : j < b
    · rw [mix, ite_eq_left h]
    · rw [mix, ite_eq_right h, hi j (by omega)]
  · rw [mix_edge]
    exact last
  · exact (mix_edge _ _ _).le
  · exact le_rfl

/-- Make the remaining increases in decreasing order of rank. -/
theorem downward (ox : Sorted n x) (oy : Sorted n y)
    (hab : a ≤ b) (hb : b < n) (allowed : ∀ i, a ≤ i → i ≤ b → I i)
    (lo : ∀ i, i < a → y i = x i) (hi : ∀ i, b < i → y i = x i)
    (inc : ∀ i, x i ≤ y i) : Walk n I x (x b) y (y a) := by
  have ord : ∀ t, Sorted n (mix y x t) := by
    intro t i j hij hj
    by_cases h : j < t
    · rw [mix, mix, ite_eq_left h, ite_eq_left (by omega)]
      exact ox _ _ hij hj
    rw [show mix y x t j = y j from ite_eq_right h]
    by_cases ha : i < t
    · rw [mix, ite_eq_left ha]
      exact (inc i).trans (oy _ _ hij hj)
    · rw [mix, ite_eq_right ha]
      exact oy _ _ hij hj
  have walk : ∀ t, t ≤ b → a ≤ t → Walk n I x (x b) (mix y x t) (y t) := by
    intro t htb
    induction htb using Nat.decreasingInduction with
    | self =>
      intro _
      apply one ox (ord _) hb (allowed b hab le_rfl)
      · intro j hj
        by_cases h : j < b
        · rw [mix, ite_eq_left h]
        · rw [mix, ite_eq_right h, hi j (by omega)]
      · rw [mix_edge]
        exact inc _
      · exact le_rfl
      · exact (mix_edge _ _ _).ge
    | of_succ t htb ih =>
      intro hat
      apply (ih (by omega)).append
      apply one (ord _) (ord _) (by omega : t < n) (allowed t hat htb.le)
        (fun j hj => (mix_other y x t j hj).symm)
      · rw [mix_next, mix_edge]
        exact inc _
      · rw [mix_next]
        exact (inc t).trans (oy _ _ (by omega) (by omega))
      · exact (mix_edge _ _ _).ge
  have w := walk a hab le_rfl
  rw [mix_start y x a (fun i hi => (lo i hi).symm)] at w
  exact w


/-- The interlacing criterion is sufficient for a legal finite walk. -/
theorem interlace (ox : Sorted n x) (oy : Sorted n y)
    (hab : a ≤ b) (hb : b < n) (allowed : ∀ i, a ≤ i → i ≤ b → I i)
    (lo : ∀ i, i < a → y i = x i) (hi : ∀ i, b < i → y i = x i)
    (inter : ∀ i, a ≤ i → i < b → x (i+1) ≤ y i) (last : x b ≤ y b) :
    Walk n I x (x a) y (y a) := by
  let z := fun i => if a ≤ i ∧ i < b then x (i+1) else y i
  have zl : ∀ i, i < a → z i = x i := by
    intro i h
    exact (ite_eq_right (by omega : ¬ (a ≤ i ∧ i < b))).trans (lo i h)
  have zh : ∀ i, b ≤ i → z i = y i := by
    intro i h
    exact ite_eq_right (by omega)
  have shift : ∀ i, a ≤ i → i < b → z i = x (i+1) :=
    fun _ h h' => ite_eq_left ⟨h, h'⟩
  have inc : ∀ i, z i ≤ y i := by
    intro i
    by_cases h : a ≤ i ∧ i < b
    · rw [shift i h.1 h.2]
      exact inter i h.1 h.2
    · exact (show z i = y i from ite_eq_right h).le
  have above : ∀ i, x i ≤ z i := by
    intro i
    by_cases h : i < a
    · exact (zl i h).ge
    by_cases h' : i < b
    · rw [shift i (by omega) h']
      exact ox _ _ (by omega) (by omega)
    rw [zh i (by omega)]
    by_cases h'' : i = b
    · rw [h'']
      exact last
    · exact (hi i (by omega)).ge
  have oz : Sorted n z := by
    intro i j hij hj
    by_cases eq : i = j
    · rw [eq]
    by_cases h : i < a
    · rw [zl i h]
      exact (ox _ _ hij hj).trans (above j)
    by_cases h' : i < b
    · rw [shift i (by omega) h']
      exact (ox _ _ (by omega) hj).trans (above j)
    rw [zh j (by omega)]
    exact (inc i).trans (oy _ _ hij hj)
  have up := upward ox oz hab hb allowed zl
    (fun i h => (zh i h.le).trans (hi i h)) shift (above b)
  exact up.append (downward oz oy hab hb allowed
    (fun i h => (lo i h).trans (zl i h).symm)
    (fun i h => (zh i h.le).symm) inc)

end
end Transition.Window.Walk
