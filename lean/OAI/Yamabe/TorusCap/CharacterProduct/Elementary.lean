module

public import Mathlib.Analysis.Complex.Circle

namespace OAI

@[expose] public section
noncomputable section

/-!
# Rotation of a lowering-root equation to a product equation

In scalar coordinates at an interior slot, rotate
`z = 0` to `x * y = 0` using the equation `(1-t) z = t conj (κ x y)`.
The cubic stays nonnegative on zeros.
-/

namespace Yamabe.TorusCap.CharacterProduct

set_option autoImplicit false

open scoped ComplexConjugate

variable {κ : ℂ}

def anti (hκ : κ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 κ hκ)).restrictScalars ℝ).trans
    (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))

theorem anti_apply (hκ : κ ≠ 0) (w : ℂ) :
    anti hκ w = -conj (κ * w) := by
  rw [mul_comm κ]
  rfl

theorem anti_equiv (hκ : κ ≠ 0) (w : ℂ) (a b : Circle) (h : b * a = 1) :
    anti hκ ((a : ℂ) * w) = (b : ℂ) * anti hκ w := by
  rw [anti_apply, anti_apply, mul_left_comm, map_mul]
  rw [show b = a⁻¹ from eq_inv_of_mul_eq_one_left h, Circle.coe_inv_eq_conj, mul_neg]

private theorem rotation {z w : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-t) • z = t • conj w) : 0 ≤ (w * z).re := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · have : w = 0 := by simpa using h.symm
    simp [this]
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    calc (0:ℝ) ≤ t * Complex.normSq w := mul_nonneg ht.1 (Complex.normSq_nonneg w)
      _ = (t • (Complex.normSq w : ℂ)).re := by simp
      _ = ((1-t) • (w * z)).re := by
            rw [← Complex.mul_conj, ← mul_smul_comm, ← h, mul_smul_comm]
      _ = _ := by simp

theorem rotation_nonneg (hκ : κ ≠ 0) (z x y : ℂ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-t) • z + t • anti hκ (x * y) = 0) :
    0 ≤ (κ * z * x * y).re := by
  rw [show κ * z * x * y = κ * (x * y) * z by ac_rfl]
  apply rotation ht
  rw [anti_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

end Yamabe.TorusCap.CharacterProduct

/-!
# Swap one edge coordinate
-/

namespace Yamabe.TorusCap.CharacterProduct

set_option autoImplicit false

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

abbrev Target (Y : Type) (n : ℕ) := (Y × (Fin n → ℂ)) × ℂ

section

variable (j : Fin n)

def smoothWithinAt (x : Target Y n) : Target Y n :=
  ((x.1.1, fun i => if i = j then x.2 else x.1.2 i), x.1.2 j)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem smoothWithinAt_smoothWithinAt (x : Target Y n) : smoothWithinAt j
    (smoothWithinAt j x) = x := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    by_cases he : i = j <;> simp only [smoothWithinAt, he, ↓reduceIte]
  · simp only [smoothWithinAt, ↓reduceIte]

omit [NormedSpace ℝ Y] in
theorem smoothWithinAt_continuous : Continuous (smoothWithinAt (Y := Y) j) := by
  refine (continuous_fst.fst.prodMk ?_).prodMk
    ((continuous_apply j).comp continuous_fst.snd)
  apply continuous_pi
  intro i
  change Continuous (fun x : Target Y n => if i = j then _ else _)
  split
  · exact continuous_snd
  · exact (continuous_apply i).comp continuous_fst.snd

def swap : Target Y n ≃L[ℝ] Target Y n where
  toFun := smoothWithinAt j
  invFun := smoothWithinAt j
  left_inv := smoothWithinAt_smoothWithinAt j
  right_inv := smoothWithinAt_smoothWithinAt j
  continuous_toFun := smoothWithinAt_continuous j
  continuous_invFun := smoothWithinAt_continuous j
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    simp only [smoothWithinAt, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split <;> rfl
  map_smul' r x := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    simp only [smoothWithinAt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split <;> rfl

/-- Criterion matching two points under swap. -/
theorem swap_eq (x y : Target Y n)
    (hy : x.1.1 = y.1.1)
    (hd : ∀ i, i ≠ j → x.1.2 i = y.1.2 i)
    (hj : x.2 = y.1.2 j)
    (he : x.1.2 j = y.2) : swap j x = y := by
  refine Prod.ext (Prod.ext hy ?_) he
  funext i
  change (if i = j then x.2 else _) = _
  split
  · subst i; exact hj
  · exact hd _ ‹_›

theorem swap_coord (x : Target Y n) {i : Fin n} (hi : i ≠ j) :
    (swap j x).1.2 i = x.1.2 i :=
  ite_eq_right hi

theorem swap_coord_j (x : Target Y n) : (swap j x).1.2 j = x.2 :=
  ite_eq_left rfl

theorem swap_last (x : Target Y n) : (swap j x).2 = x.1.2 j := rfl

end

end Yamabe.TorusCap.CharacterProduct

/-!
# Propagation on the slot path

Each vertex (slot) carries a degree, as does each edge between consecutive slots.
Suppose the following local rules:
* Slots match incident edges in defined-ness.
* Among a slot and its incident edges, if all but one are known zero then all are zero.

Then defined-ness propagates globally. Also, if all but one slot are known zero, then all
slots are zero. (Same would work on a tree.)
-/

namespace Yamabe.TorusCap.CharacterProduct

set_option autoImplicit false

variable {n : ℕ}
variable (D : Fin (n+1) → Option ℕ) (B : Fin n → Option ℕ) (k : Fin (n+1))

/-- Zero message from edge to left. -/
def Left : Prop :=
  ∀ i : Fin n, i.val + 1 = k.val → B i = some 0

def Right : Prop :=
  ∀ j : Fin n, j.val = k.val → B j = some 0

structure Rule : Prop where
  none_left (i : Fin n) (hi : i.val + 1 = k.val) : D k = none ↔ B i = none
  none_right (j : Fin n) (hj : j.val = k.val) : D k = none ↔ B j = none
  slot : Left B k → Right B k → D k = some 0
  left : D k = some 0 → Right B k → Left B k
  right : D k = some 0 → Left B k → Right B k

variable {D B k}

/-- Global defined-ness propagation. -/
theorem none_at (hr : ∀ k, Rule D B k) (i j : Fin (n+1)) :
    D i = none → D j = none := by
  suffices h : ∀ l, D l = none ↔ D 0 = none from
    ((h i).trans (h j).symm).mp
  apply Fin.induction
  · rfl
  · intro k ih
    rw [(hr _).none_left k rfl, ← (hr k.castSucc).none_right k rfl, ih]

/-- Global zero message passing. -/
theorem zero_at (hr : ∀ k, Rule D B k) (i : Fin (n+1))
    (h : ∀ j, j ≠ i → D j = some 0) : D i = some 0 := by
  have l : ∀ k, k.val ≤ i.val → Left B k := by
    apply Fin.induction
    · intro _ _ _
      have : (0 : Fin (n+1)).val = 0 := rfl
      omega
    · intro k ih hk j hj
      have h1 : k.castSucc.val = k.val := rfl
      have h2 : k.succ.val = k.val + 1 := rfl
      have he : j = k := Fin.ext (by omega)
      subst j
      exact (hr k.castSucc).right (h _ (by omega)) (ih (by omega)) k rfl
  have r : ∀ k, i.val ≤ k.val → Right B k := by
    apply Fin.reverseInduction
    · intro _ _ _
      have : (Fin.last n).val = n := rfl
      omega
    · intro k ih hk j hj
      have h1 : k.castSucc.val = k.val := rfl
      have h2 : k.succ.val = k.val + 1 := rfl
      have he : j = k := Fin.ext (by omega)
      subst j
      exact (hr k.succ).left (h _ (by omega)) (ih (by omega)) k rfl
  exact (hr i).slot (l _ (Nat.le_refl _)) (r _ (Nat.le_refl _))

theorem left_iff (i : Fin n) (hi : i.val + 1 = k.val) :
    Left B k ↔ B i = some 0 := by
  constructor
  · intro h
    exact h i hi
  · intro h j hj
    rwa [show j = i from Fin.ext (by omega)]

theorem right_iff (j : Fin n) (hj : j.val = k.val) :
    Right B k ↔ B j = some 0 := by
  constructor
  · intro h
    exact h j hj
  · intro h i hi
    rwa [show i = j from Fin.ext (by omega)]

/-- Endpoint equivalence used in the slot proof. -/
def SameVanishingAndFiniteness (d b : Option ℕ) : Prop :=
  (d = none ↔ b = none) ∧ (d = some 0 ↔ b = some 0)

theorem SameVanishingAndFiniteness.of_euler (t : Option ℕ) {d b : Option ℕ} {a c : ℕ}
    (ha : a ≠ 0) (hc : c ≠ 0)
    (hd : d = t.map (a * ·)) (hb : b = t.map (c * ·)) : SameVanishingAndFiniteness d b := by
  rw [hd, hb]
  cases t <;> simp [SameVanishingAndFiniteness, ha, hc]

theorem Rule.start (hk : k.val = 0)
    (j : Fin n) (hj : j.val = k.val)
    (h : SameVanishingAndFiniteness (D k) (B j)) : Rule D B k where
  none_left _ _ := by omega
  none_right i _ := by
    rw [show i = j from Fin.ext (by omega)]
    exact h.1
  slot _ r := h.2.mpr (r j hj)
  left _ _ _ _ := by omega
  right d _ := (right_iff j hj).mpr (h.2.mp d)

theorem Rule.finish (hk : k.val = n)
    (i : Fin n) (hi : i.val + 1 = k.val)
    (h : SameVanishingAndFiniteness (D k) (B i)) : Rule D B k where
  none_left j _ := by
    rw [show j = i from Fin.ext (by omega)]
    exact h.1
  none_right _ _ := by omega
  slot l _ := h.2.mpr (l i hi)
  left d _ := (left_iff i hi).mpr (h.2.mp d)
  right _ _ _ _ := by omega

theorem Rule.mid
    (i j : Fin n) (hi : i.val + 1 = k.val) (hj : j.val = k.val)
    (hl : D k = none ↔ B i = none)
    (hr : D k = none ↔ B j = none)
    (hs : B i = some 0 → B j = some 0 → D k = some 0)
    (hsl : D k = some 0 → B j = some 0 → B i = some 0)
    (hsr : D k = some 0 → B i = some 0 → B j = some 0) :
    Rule D B k where
  none_left x _ := by rwa [show x = i from Fin.ext (by omega)]
  none_right x _ := by rwa [show x = j from Fin.ext (by omega)]
  slot l r := hs (l i hi) (r j hj)
  left d r := (left_iff i hi).mpr (hsl d (r j hj))
  right d l := (right_iff j hj).mpr (hsr d (l i hi))

end Yamabe.TorusCap.CharacterProduct

end

end

end OAI
