module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTransport
public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
public import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Finite-meter geometric lemmas

The bridge is a narrow dependency on EN's general grading and
heating theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L}

class CostBridge (G : Geo finiteKit) : Prop where
  grade_tens {X Y : L} (x : State G X) (y : State G Y) :
    grade (x ⊗ₑ y) = (x,y)
  grade_lon {X Y : L} (x : State G (X.prod Y)) :
    lon (grade x).1 + lon (grade x).2 = lon x
  grade_dist {X Y : L} (x y : State G (X.prod Y)) :
    dist (grade x).1 (grade y).1 ^ 2 + dist (grade x).2 (grade y).2 ^ 2 ≤
      dist x y ^ 2
  heat_bill {X Y : L} (p : Piece X Y) (x : State G X) {t δ}
    (ht : 0 ≤ t) (hd : 0 ≤ δ) :
    bill δ (heat p x t) (readLine G p t) ≤ cost δ x
  heat_sees {X Y : L} (p : Piece X Y) {x : State G X} {t}
    (ht : 0 ≤ t) {A : AL} {r : Em G A} {f} (h : Sees r x f) :
    Sees r (heat p x t) f

  heat_warms {X Y : L} (p : Piece X Y) {x : State G X} {t}
    (ht : 0 ≤ t) {A : AL} {r : Em G A} {f : Y → A} (h : Sees r x (f ∘ p)) :
    Sees (r.translate t) (heat p x t) (f ∘ p)

lemma Sees.cool {x : State G X} {r : Em G A} {t : ℝ} {f : X → A}
    (h : Sees (r.translate t) x f) :
    Sees r (warm x (-t)) f := by
  unfold Sees
  simpa only [Em.state_translate, warm_neg] using h.emit.warm (-t)

lemma bill_tens (δ : ℝ) (x u : State G X) (y v : State G Y) :
    bill δ (x ⊗ₑ y) (u ⊗ₑ v) = bill δ x u + bill δ y v := by
  unfold bill
  rw [lon_tens, lon_tens, dist_tens_sq]
  ring

lemma cost_tens (δ : ℝ) (x : State G X) (y : State G Y) :
    cost δ (x ⊗ₑ y) = cost δ x + cost δ y := by
  simpa using bill_tens δ x 0 y 0

lemma cost_zero (G : Geo finiteKit) (X) (δ : ℝ) :
    cost δ (0 : State G X) = 0 := by simp [cost]

lemma bill_warm (δ : ℝ) (x y : State G X) (t : ℝ) :
    bill δ (warm x t) (warm y t) = bill δ x y := by
  rw [bill,bill,lon_warm,lon_warm,add_sub_add_right_eq_sub,dist_warm]

lemma cost_cool (δ : ℝ) (x : State G X) (t : ℝ) :
    cost δ (warm x (-t)) = bill δ x (anchor G X t) := by
  rw [anchor, ← bill_warm δ x _ (-t), warm_neg, bill_zero]

lemma bill_push (δ : ℝ) (e : Lab.Gate X Y) (x y : State G X) :
    bill δ (push e x) (push e y) = bill δ x y := by
  rw [bill,bill,lon_push,lon_push,dist_push]

lemma low_push (e : Lab.Gate X Y) {x : State G X} {t}
    (h : LowAll x t) : LowAll (push e x) t := by
  intro A f
  change Sees (Em.c G A t) _ (f : Y → A)
  rw [sees_iff, miss_push, ← sees_iff]
  exact sees_low h _ _

lemma low_zero (G : Geo finiteKit) (X) : LowAll (0 : State G X) 0 := by
  intro A f
  change Emit _ _ _ _
  simpa using emit_anchor G A f (le_refl (0 : ℝ))

section

variable [CostBridge G]

lemma bill_grade (x : State G (X.prod Y)) (u : State G X) (v : State G Y)
    {δ} (hd : 0 ≤ δ) :
    bill δ (grade x).1 u + bill δ (grade x).2 v ≤ bill δ x (u ⊗ₑ v) := by
  have h := CostBridge.grade_dist x (u ⊗ₑ v)
  rw [CostBridge.grade_tens] at h
  unfold bill
  rw [lon_tens, ← CostBridge.grade_lon x]
  linarith only [mul_le_mul_of_nonneg_left h hd]

lemma dist_grade_fst (x y : State G (X.prod Y)) :
    dist (grade x).1 (grade y).1 ≤ dist x y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (CostBridge.grade_dist x y)) dist_nonneg

lemma dist_grade_snd (x y : State G (X.prod Y)) :
    dist (grade x).2 (grade y).2 ≤ dist x y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _))
    (CostBridge.grade_dist x y)) dist_nonneg

lemma promote_dist (r : Em G A) (x y : State G X) (f : X → A) :
    dist (promote r x f) (promote r y f) ≤ dist x y := by
  refine (dist_grade_snd ..).trans ?_
  rw [joined,joined,dist_push,dist_tens_tens_right]

end

section

variable [FiniteAPI G]

lemma low_grade_fst {x : State G (X.prod Y)} {t} (hx : LowAll x t) :
    LowAll (grade x).1 t := by
  intro A f
  change Sees (Em.c G A t) _ (f : X → A)
  exact sees_iff.mpr (le_antisymm ((miss_fst ..).trans_eq (sees_low hx _ _).zero) (miss_nonneg ..))

lemma low_grade_snd {x : State G (X.prod Y)} {t} (hx : LowAll x t) :
    LowAll (grade x).2 t := by
  intro A f
  change Sees (Em.c G A t) _ (f : Y → A)
  exact sees_iff.mpr (le_antisymm ((miss_snd ..).trans_eq (sees_low hx _ _).zero) (miss_nonneg ..))

lemma fresh_le {x : State G A.lab} {r : Em G A} (h : Sees r x id)
    (hr : Em.c G A 0 ≤ r) {δ} (hd : 0 ≤ δ) : cap δ r ≤ cost δ x :=
  le_trans (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))) (fresh h hr hd)

end

section

variable [B.OK] [TapAPI B]

lemma low_of_sees {x : State B.geo A.lab} {t}
    (h : Sees (Em.c B.geo A t) x id) : LowAll x t := by
  rw [← B.shade_const] at h
  intro C f
  change Sees (Em.c B.geo C t) _ (f : A → C)
  rw [← B.shade_const]
  exact TapAPI.sees_tap (.const t) h C f

lemma low_tens {A C : AL} {x : State B.geo A.lab} {y : State B.geo C.lab} {t}
    (hx : LowAll x t) (hy : LowAll y t) : LowAll (x ⊗ₑ y) t := by
  apply low_of_sees (B := B) (A := A.prod C)
  have h := ((sees_low hx (A.prod C) (fun a => (a,0))).fst y).add
    ((sees_low hy (A.prod C) (fun c => (0,c))).snd x)
  convert h using 1
  funext ⟨a,c⟩
  change (a,c) = (a + 0, 0 + c)
  rw [add_zero,zero_add]

end

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
