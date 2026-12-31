module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.Port
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Move
public import OAI.NumberTheory.Langlands.Covers

/-!
# Pennant slots on a horizontal stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

open ArithmeticIntersections
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable (X : Pennant P L G)
variable (S T : HStage R) (m : Arith.BasedTMap S.F T.F)

/-- Readiness to lift and move at one profile. -/
structure Ready (l : t.Label G) (f : Profile G) : Prop where
  uses : X.tape.uses = t.uses
  neutral {w} : 0 ≤ w + X.shift → (X.T w).Neutral
  ambient : X.label.HasSlots
  stage : S.HasSlots X.label
  slotOK : l.SlotOK 0 f
  ok (w) : (S.slots X.label).OK w f

abbrev slotH (w : ℝ) := (S.slots X.label).slot (w + X.shift)

abbrev slotCmp (w : ℝ) (f) : Mor (S.realize.c (X.slotH S w f).obj) (X.slot w f).obj :=
  S.realizeSlot X.label (w + X.shift) f

abbrev slotMove (w : ℝ) (f g) :
    Mor (m.c (X.slotH S w f).obj) (X.slotH T w g).obj :=
  S.moveSlot T X.label m (w + X.shift) f g

abbrev Moves := S.Moves T X.label m

abbrev portCmp (w : ℝ) (f) (A : R.N) :
    Mor (S.realize.c ((X.slotH S w f).obj ⊗ₒ (S.F.bundle A).obj))
      ((X.slot w f).obj ⊗ₒ (R.ofN A).obj) :=
  S.realize.cT.pairCmp (X.slotCmp S w f) (S.realize.ciso A).hom

abbrev portMove (w : ℝ) (f g) (A : R.N) :
    Mor (m.c ((X.slotH S w f).obj ⊗ₒ (S.F.bundle A).obj))
      ((X.slotH T w g).obj ⊗ₒ (T.F.bundle A).obj) :=
  m.cT.pairCmp (X.slotMove S T m w f g) (m.ciso A).hom

variable {X S} {Y : Pennant P L G}

def Map.slotH (a : X.Map Y) (S : HStage R) (w) (f) :
    Mor (X.slotH S w f).obj (Y.slotH S w f).obj :=
  S.realize.c.liftArrow (X.slotCmp S w f) (Y.slotCmp S w f) (a.slot w f)

def Port.slotH (A B : R.N) (a : X.Port Y (R.ofN A) (R.ofN B)) (S : HStage R) (w) (f) :
    Mor ((X.slotH S w f).obj ⊗ₒ (S.F.bundle A).obj)
      ((Y.slotH S w f).obj ⊗ₒ (S.F.bundle B).obj) :=
  S.realize.c.liftArrow (X.portCmp S w f A) (Y.portCmp S w f B) (a.slot w f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant
