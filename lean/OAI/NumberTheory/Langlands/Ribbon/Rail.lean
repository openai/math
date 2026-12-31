module

public import OAI.NumberTheory.Langlands.RibbonBasic
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Charging objects by the ribbon

`I.hold X x` is shorthand for `X ⊗ₒ I.obj x`, with the obvious action on
arrows. The charge `x` may be e.g. proportional to grade. We allow
*equalities* between real parameters to appear throughout the API, via
`I.change` rather than casting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] (I : Ribbon C) {X Y Z X' Y' : C}

abbrev hold (X : C) (x : ℝ) : C :=
  X ⊗ₒ I.obj x

def holdMap (f : Mor X Y) (x y : ℝ) : Mor (I.hold X x) (I.hold Y y) :=
  f ⊗ₐ I.change x y

def holdMul (X : C) (x : ℝ) (Y : C) (y z : ℝ) (h : x+y = z) :
    IsoA (I.hold X x ⊗ₒ I.hold Y y) (I.hold (X ⊗ₒ Y) z) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor ((I.mul x y).trans (I.changeIso h)))

def holdUnit (x : ℝ) (h : 0 = x) : IsoA (tUnit C) (I.hold (tUnit C) x) :=
  (tLUnit _).symm.trans ((IsoA.refl _).tensor (I.unit.trans (I.changeIso h)))

variable {x y z x' y' z' : ℝ}

theorem holdMap_id (X : C) (x : ℝ) :
    I.holdMap (aid X) x x = aid (I.hold X x) := by
  simp [holdMap, hold]

theorem holdMap_add (f g : Mor X Y) (x y : ℝ) :
    I.holdMap (f+g) x y = I.holdMap f x y + I.holdMap g x y :=
  add_tMap _ _ _

theorem holdMap_seq (h : x = y ∨ y = z) (f : Mor X Y) (g : Mor Y Z) :
    I.holdMap (f ≫ₐ g) x z = I.holdMap f x y ≫ₐ I.holdMap g y z := by
  unfold holdMap
  rw [tMap_seq_tMap]
  rcases h with h | h
  · rw [I.change_seq_left h]
  · rw [I.change_seq_right _ h]

theorem holdMul_nat (f : Mor X X') (g : Mor Y Y') (hz : x+y = z)
    (hz' : x'+y' = z') (h : x = x' ∨ y = y') :
    I.holdMap f x x' ⊗ₐ I.holdMap g y y' ≫ₐ (I.holdMul _ _ _ _ _ hz').hom =
      (I.holdMul _ _ _ _ _ hz).hom ≫ₐ I.holdMap (f ⊗ₐ g) _ _ := by
  subst z z'
  simp only [holdMap, holdMul, hold, IsoA.trans, IsoA.refl, changeIso, IsoA.tensor,
    change_self, Mor.seq_aid, Mor.seq_assoc, raₐ% tInterchange_nat,
    tMap_seq_tMap, Mor.aid_seq]
  rcases h with h | h
  · subst x'; rw [I.change_self, I.change_mul_left]
  · subst y'; rw [I.change_self, I.change_mul_right]

private theorem holdMul_hom (X Y : C) (x y : ℝ) :
    (I.holdMul X x Y y _ rfl).hom =
      (tInterchange ..).hom ≫ₐ _ ◁ₐ (I.mul x y).hom := by
  simp [hold, holdMul, IsoA.trans, IsoA.refl, changeIso, IsoA.tensor]

theorem hold_braid (X Y : C) (hz : x+y = z) (hz' : y+x = z') :
    (I.holdMul X x Y y z hz).hom ≫ₐ I.holdMap (tBraid ..).hom z z' =
      (tBraid ..).hom ≫ₐ (I.holdMul Y y X x z' hz').hom := by
  subst z z'
  rw [I.holdMul_hom, I.holdMul_hom]
  unfold holdMap
  rw [Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, I.braid,
    ← raₐ% tInterchange_braid, tMap_seq_tMap, Mor.seq_aid]

private theorem slideL (X Y Z : C) {W W' : C} (f : Mor W W') :
    (X ◁ₐ f) ▷ₐ (Y ⊗ₒ Z) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ _ ◁ₐ (f ▷ₐ Z) := by
  simpa only [tMap_aid] using tInterchange_nat (aid X) f (aid Y) (aid Z)

private theorem slideR (X Y Z : C) {W W' : C} (f : Mor W W') :
    (X ⊗ₒ Y) ◁ₐ (Z ◁ₐ f) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ _ ◁ₐ (Y ◁ₐ f) := by
  simpa only [tMap_aid] using tInterchange_nat (aid X) (aid Y) (aid Z) f

theorem hold_assoc (X Y Z : C) {l r w w' : ℝ}
    (hl : x+y = l) (hr : y+z = r) (hw : l+z = w) (hw' : x+r = w') :
    (I.holdMul X x Y y l hl).hom ▷ₐ I.hold Z z ≫ₐ
        (I.holdMul _ l _ z w hw).hom ≫ₐ I.holdMap (tAssoc ..).hom w w' =
      (tAssoc ..).hom ≫ₐ I.hold X x ◁ₐ (I.holdMul Y y Z z r hr).hom ≫ₐ
        (I.holdMul _ x _ r w' hw').hom := by
  subst l r w w'
  simp only [holdMul_hom]
  simp only [hold, holdMap, wl_seq, wr_seq, Mor.seq_assoc]
  rw [raₐ% slideL, raₐ% slideR, ← raₐ% tInterchange_assoc]
  simp only [tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, I.assoc]

private theorem holdUnit_hom :
    (I.holdUnit 0 rfl).hom =
      (tLUnit _).inv ≫ₐ _ ◁ₐ I.unit.hom := by
  simp [hold, holdUnit, IsoA.trans, IsoA.refl, changeIso, IsoA.tensor, IsoA.symm]

theorem hold_lunit (X : C) (hy : 0 = y) (hz : y+x = z) :
    (I.holdUnit y hy).hom ▷ₐ I.hold X x ≫ₐ (I.holdMul _ y _ x z hz).hom ≫ₐ
        I.holdMap (tLUnit X).hom z x =
      (tLUnit (I.hold X x)).hom := by
  subst y z
  rw [I.holdMul_hom, I.holdUnit_hom]
  simp only [hold, holdMap, wr_seq, Mor.seq_assoc]
  rw [raₐ% slideL]
  simp only [tMap_seq_tMap, Mor.aid_seq, I.lunit]
  rw [tInterchange_lUnit, ← Mor.seq_assoc, ← wr_seq]
  simp

theorem hold_runit (X : C) (hy : 0 = y) (hz : x+y = z) :
    I.hold X x ◁ₐ (I.holdUnit y hy).hom ≫ₐ (I.holdMul _ x _ y z hz).hom ≫ₐ
        I.holdMap (tRUnit X).hom z x =
      (tRUnit (I.hold X x)).hom := by
  subst y z
  rw [I.holdMul_hom, I.holdUnit_hom]
  simp only [hold, holdMap, wl_seq, Mor.seq_assoc]
  rw [raₐ% slideR]
  simp only [tMap_seq_tMap, Mor.aid_seq, I.runit]
  rw [tInterchange_rUnit, ← Mor.seq_assoc, ← wl_seq]
  simp

theorem hold_scalar (f : Mor (tUnit C) (tUnit C)) (hx : 0 = x) :
    (I.holdUnit x hx).hom ≫ₐ I.holdMap f x x = f ≫ₐ (I.holdUnit x hx).hom := by
  subst x
  rw [I.holdUnit_hom]
  simp only [hold, holdMap, change_self]
  strings

end OAI.NumberTheory.Langlands.Ribbon
