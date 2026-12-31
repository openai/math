module

public import OAI.NumberTheory.Langlands.ED.Diagram.EMeterDefs
public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Framed lists

An elliptic family with a spectator frame on the right, and a label that
acts on this enlarged family. Given an edge label on two spectators we can
form joint labels on two enlarged families.

Raw data definitions; validity conditions separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open CategoryTheory.Langlands

open ArithmeticIntersections ED
open scoped Ac

/-- Generic-cuts wire system of bundles (not necessarily neutral). -/
abbrev wires (R : Arith) : WireSys R.B := R.genT.wireSys

variable {R : Arith}

abbrev Label (X : R.B) (Y : Type) [MeasurableSpace Y] := (wires R).Label X Y


section

variable {C : Ac} [Tensor C] {S : WireSys C}
  {X X' P : C} {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]

/-- Edge on positions 2 and 4. -/
def edge24 (r : S.Label (P ⊗ₒ P) G) (X X' : C) :
    S.Label ((X ⊗ₒ P) ⊗ₒ (X' ⊗ₒ P)) G :=
  (r.lcyl (X ⊗ₒ X')).iso (tInterchange ..).symm

/-- Join two framed labels and the edge between their frames. -/
def weaveRaw (m : S.Label (X ⊗ₒ P) Y) (m' : S.Label (X' ⊗ₒ P) Y')
    (r : S.Label (P ⊗ₒ P) G) :
    S.Label ((X ⊗ₒ P) ⊗ₒ (X' ⊗ₒ P)) ((Y × Y') × G) :=
  ((m.cyl _).prod (m'.lcyl _)).prod (edge24 r X X')

def EdgeComm (m : S.Label (X ⊗ₒ P) Y) (r : S.Label (P ⊗ₒ P) G) : Prop :=
  (m.cyl12 P).Commute (r.lcyl X)

/-- Enrich by unary gauge on the spectator. -/
def enrichRaw (m : S.Label (X ⊗ₒ P) Y) (u : S.Label P G) : S.Label (X ⊗ₒ P) (Y × G) :=
  m.prod (u.lcyl X)

end

variable [Division]

structure FramedList (P : R.B) (d Y : Type) [Fintype d] [MeasurableSpace Y] where
  A : Diagram d R.B
  m : Label (A 0 ⊗ₒ P) Y


namespace FramedList

variable {P : R.B} {d e Y Y' G : Type} [Fintype d] [Fintype e]
  [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]
  (F : FramedList P d Y)

/-- The enlarged family. -/
abbrev full := F.A.post (tRight P)

abbrev Comm (r : Label (P ⊗ₒ P) G) := EdgeComm F.m r

abbrev weave (F' : FramedList P e Y') (r : Label (P ⊗ₒ P) G) :=
  weaveRaw F.m F'.m r

def enrich (u : Label P G) : FramedList P d (Y × G) :=
  ⟨F.A, enrichRaw F.m u⟩

/-- Common base and framed label up to isomorphism. -/
def Same (F' : FramedList P e Y) : Prop :=
  ∃ i : IsoA (F.A 0) (F'.A 0), F.m.iso (i.tensor (.refl P)) = F'.m

end FramedList


variable {d e Y Y' G : Type} [Fintype d] [Fintype e]
  [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]
  {P : R.B}

abbrev TensorSplit {C : Ac} [SemTensor C] (A : Diagram d C) (B : Diagram e C)
    (X : Diagram (d ⊕ e) C) :=
  Splitting (tensorBi C) Set.univ Set.univ A B X

/-- Base comparison. -/
def baseSplit {C : Ac} [SemTensor C] {A : Diagram d C} {B : Diagram e C}
    {X : Diagram (d ⊕ e) C} (i : TensorSplit A B X) :
    IsoA (X 0) (A 0 ⊗ₒ B 0) :=
  i.isoAt (Set.mem_univ 0) (Set.mem_univ 0) (by simp)

/-- Price of a label on a pair base (pricing in the tensor-crossing family). -/
def pairPrice (s : Scalar R) (A : Diagram d R.B) (B : Diagram e R.B)
    (m : Label (A 0 ⊗ₒ B 0) Y) (x y : d ⊕ e → ℂ) (E : Set Y) : ℂ := by
  classical
  let X := cross s.target A B
  exact if h : IsBox s.target (tensorBi _) Set.univ Set.univ A B X then
      X.price (m.iso (baseSplit h.splitting).symm) x y E
    else 0

namespace FramedList

variable (F : FramedList P d Y)

/-- The FramedList is well-behaved in arithmetic with given frame comparison cocycle. -/
structure Valid (s : Scalar R) (r : Label (P ⊗ₒ P) G) : Prop where
  horizontal : s.Horizontal F.A
  paints : F.full.Paints F.m
  comm : F.Comm r

def map (f : Y → Y') (hf : Measurable f) : FramedList P d Y' :=
  ⟨F.A, F.m.map f hf⟩

abbrev price := F.full.price F.m

abbrev crossPrice (s : Scalar R) (F' : FramedList P e Y') (r : Label (P ⊗ₒ P) G) :=
  pairPrice s F.full F'.full (F.weave F' r)

end FramedList

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
