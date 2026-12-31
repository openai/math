module

public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.DG.DMap.DMap

/-!
# Kneeboard support theorem interface for a priced lookout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard


open _root_.CategoryTheory DG Calibration Collapse

variable {C D : DGCat.{0}} [Stable C] [Stable D] {E : Type} [AddCommMonoid E]

/-- Support predicate: `n` times the mark kills after display. -/
def recess (L : C ⟶ D) (m : E → Mark D) (e : E) (n : ℕ) (X : C.Obj) : Prop :=
  (m (n • e)).arrow (L.obj X) = 0

def LowGear (Q : Price D.triCat) (g : Mark D) :=
  Q.Strict Q g.h (1 / 1000)

structure Gantry (P : Price C.triCat) (Q : Price D.triCat)
    (L : C ⟶ D) (m : E → Mark D) (e f : E) (a b : Mark C) : Prop where
  law : Mark.Law m
  backsA : a.BacksMap (m e) L
  backsB : b.BacksMap (m f) L
  zero (X) : (m (e + f)).arrow X = 0
  flat (X) : Nonempty ((m (e + f)).obj X ≅ X)
  shows : ∃ r, L.Shows P Q r
  lowE : LowGear Q (m e)
  lowF : LowGear Q (m f)
  low20E : LowGear Q (m ((20 : ℕ) • e))
  low20F : LowGear Q (m ((20 : ℕ) • f))

class RecessLaw : Prop where
  cover {C D : DGCat.{0}} [Stable C] [Stable D] {E : Type} [AddCommMonoid E]
    {P : Price C.triCat} {Q : Price D.triCat}
    {L : C ⟶ D} {m : E → Mark D} {e f : E} {a b : Mark C} :
    Gantry P Q L m e f a b →
    IsCover P (recess L m e) (recess L m f) 20

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
