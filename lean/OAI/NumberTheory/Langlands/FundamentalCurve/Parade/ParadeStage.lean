module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PennantStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.AsNeutral

/-!
# Stage lifts for a parade

Slot diagram lifts its ambient version; tape diagram also has its
neutral-wire version. These tape statements are on the tape domain
only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open ArithmeticIntersections ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]
variable (F : Parade P L G d)
variable (S : HStage R)

/-- Slot diagram on a stage. -/
@[instance_reducible] def slotH (w : ℝ) (f : Profile G) : Diagram d S.H.B where
  obj W := (F W).slotH S w f
  map a := (F.map a).slotH S w f

/-- Tape diagram in wires. -/
@[instance_reducible] def Twires (w : ℝ) : Diagram d R.N where
  obj W := ((F W).T w).asN
  map {W V} a := ((F W).T w).asNMap ((F V).T w) ((F.map a).tape w)

/-- Tape diagram on a stage. -/
abbrev TH (w : ℝ) : Diagram d S.H.B :=
  (F.Twires w).post S.F.toAF

abbrev TwiresCmp (w : ℝ) (W) : Mor ((F.Twires w).post R.nIncl W) (F.T w W) :=
  ((F W).T w).fromN

/-- Comparison of tapes. -/
def TCmp (w : ℝ) (W) :
    Mor ((F.TH S w).post S.realize.bundleAF W) (F.T w W) :=
  (S.realize.iso.app _).hom ≫ₐ F.TwiresCmp w W

abbrev slotCmp (w : ℝ) (f) (W) :
    Mor ((F.slotH S w f).post S.realize.bundleAF W) (F.slot w f W) :=
  (F W).slotCmp S w f

/-- Lift of the evaluation map. -/
def evalH (w : ℝ) (f) (W) : Mor (F.TH S w W) (F.slotH S w f W) :=
  S.realize.bundleAF.liftArrow (F.TCmp S w W) (F.slotCmp S w f W) (F.eval w f W)

abbrev resH (w : ℝ) (f g) (W) :
    Mor (F.slotH S w f W) (F.slotH S w g W) :=
  (S.slots (F W).label).res _ _ _

abbrev radH (p : Nat.Primes) (u w : ℝ) (f) (W) :
    Mor (F.slotH S u f W) (F.slotH S w f W) :=
  (S.slots (F W).label).rad p _ _ _

variable (T : HStage R) (m : Arith.BasedTMap S.F T.F)

abbrev slotMove (w) (f g) (W) :
    Mor ((F.slotH S w f).post m.bundleAF W) (F.slotH T w g W) :=
  (F W).slotMove S T m w f g

end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
