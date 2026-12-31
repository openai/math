module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Border
public import OAI.NumberTheory.Langlands.AG.Ideal

/-!
Tax ideal on the total family, surviving tiny nudges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

open Layer

/-- The trivial layer with an extra parameter. No étaleness intended. -/
def Oplus (S : Shape R) (l : ℕ) : Layer S where
  level := l
  space := S.atlas l ×ₛ (plain S l).space
  t := prod.snd ≫ (plain S l).t
  base := prod.snd ≫ (plain S l).base
  lift q a x ha hq := (x.1,(plain S l).lift q a x.2 ha hq)
  t_lift _ _ _ _ _ := rfl
  base_lift _ _ _ _ _ := rfl
  map_lift _ _ _ x _ h := Prod.ext rfl ((plain S l).map_lift _ _ _ x.2 _ h)
  lift_one _ x h := Prod.ext rfl ((plain S l).lift_one _ x.2 h)
  lift_mul _ _ _ x _ _ h := Prod.ext rfl ((plain S l).lift_mul _ _ _ x.2 _ _ h)

def stain (S : Shape R) (l : ℕ) : (Oplus S l).space ⟶ Strip S l :=
  prod.map (𝟙 _) (plain S l).base

def thin (S : Shape R) : Precision S := fun _ => some 1

variable {l : ℕ}

structure Tax (Z : Set (Strip S l).Pt) (I : QIdeal (Oplus S l).space) : Prop where
  fg : I.FG
  vanishing : I.vanishing =
    ((Oplus S l).param 0).sec.zeroSet ∩ ptMap (stain S l) ⁻¹' Z
  nudge {A : R.Alg} (x : (Oplus S l).space A) (e : S.inputs A) (a : S.Actor l A)
    (ha : a.Fits ((0 : Trait S).nudge (thin S) 0 ((Oplus S l).t.app x) e)) :
    I.val ((Oplus S l).lift _ a x ha ((0 : Trait S).allowed_nudge _ _ _ _)) = I.val x

def Taxes (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, ∀ Z : Set (Strip S l).Pt, Border Z → ∃ I, Tax Z I

/-- Fiber ideal of a family ideal. -/
def charge (I : QIdeal (Oplus S l).space) (x : S.atlas l R.home) :
    QIdeal (plain S l).space :=
  I.pull (insertLeft x _)

/-- Vertical height of a fiber ideal. -/
def bill (I : QIdeal (Oplus S l).space) (x : S.atlas l R.home) :
    VHeight ((plain S l).param 0) :=
  VHeight.ofIdeal _ (charge I x)

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
