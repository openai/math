module

public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.RegsNeutral
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Sample

/-!
# The arithmetic Vocal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open LatticeModifications ArithmeticIntersections Arith EN

variable {R : Arith} [HaveSys] [LengthComplete R.G] {v : R.Place} [v.Central] [SlopeTensor R]
variable [GenericKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample v C)

namespace LatticeModifications.SkySample

open Geometry.Langlands

abbrev rows := s.h.rows s.e s.k
abbrev emb := s.h.emb s.e s.k

/-- The whole embedding of the scalar evaluation spaces lands in actual forms. -/
def Actual : Prop :=
  ∀ (A : Row R.B) (x : s.e.system A),
    ∃ L : LForm (gen C (s.rows.row A).obj),
      Finish.mk L = ((s.rows.row A).asCell (s.emb x)).val

end LatticeModifications.SkySample

namespace ArithmeticIntersections.GLift

variable {K : LabelKit} {N : Sky K R} (G : GLift N)

abbrev repAt [NeutralTensor R] (t : PosReal) : KitRep K R.N := (G.regs t).onNeutral

abbrev rep [NeutralTensor R] := G.repAt 1

/-- Image rows at every time. -/
abbrev singRow (G : GLift N) (t : PosReal) (s : SkySample v C) (A : Lab K) : Row (FB C) :=
  s.rows.row (G.row t A)

/-- Fiber print at the sample, in formal-bundle LMS. -/
def singPrint (G : GLift N) (t : PosReal) (s : SkySample v C) {A : Lab K}
    (x : State (N.fiber s.e) A) :
    FB.system C (G.singRow t s A) :=
  s.emb (G.fiber t s.e x)

variable [NeutralTensor R]

/-- Representation projected to the sample. -/
abbrev soloRep (G : GLift N) (t : PosReal) (s : SkySample v C) : KitRep K (FB C) :=
  (G.repAt t).seq s.projection.core

/-- Cell draw (corresponds definitionally to `GLift.sample`). -/
def vocalAt (G : GLift N) (t : PosReal) (s : SkySample v C) :
    Vocal (G.soloRep t s) (N.fiber s.e) where
  draw {A} x := (G.singRow t s A).asCell (G.singPrint t s x)

abbrev vocal (G : GLift N) (s : SkySample v C) := G.vocalAt 1 s

end ArithmeticIntersections.GLift

end OAI.NumberTheory.Langlands
