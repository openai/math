module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Playbill

/-!
# Watch at dusk

The donor recordings for an arbitrary excellent palace and tower,
not depending on Aux being empty. These are just the recordings (and
their musical inputs); not a P5 bandstand with pit, levels, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}]

section Take
variable {B : Base} [B.R.NeutralTensor]
variable {U : Tower B} [U.ProductLaws]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

structure Take (d : Donor U.K) (V : TFun B.R.N (FB C)) where
  still : Still U.D.sub.sys V
  cantata : Cantata d V
  mixer : Mixer d.p C
  raw (L : U.Lock) (h : d.good ≤ L.H) : Recording L (V.seq (genT C)).wireSys d.p
  owns (L : U.Lock) (h : d.good ≤ L.H) : (raw L h).Plays still cantata

variable {d : Donor U.K} {V : TFun B.R.N (FB C)}

abbrev Take.r (g : Take d V) (L : U.Lock) (h : d.good ≤ L.H) :=
  (g.owns L h).remaster

lemma Take.plays (g : Take d V) (L : U.Lock) (h : d.good ≤ L.H) :
    (g.r L h).Plays g.still g.cantata where
  good := h
  F := rfl
  still := rfl
  swing _ := rfl

end Take

variable [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B) [T.ProductLaws]

structure Watch where
  sheet (d : Donor T.K) : Take d (W.o d.p d.eval).cast

variable {W T}

structure Watch.Virtues (a : Watch W T) : Prop where
  bravo (d : Donor T.K) : Bravo d W.f (W.o d.p d.eval).cast (a.sheet d).still
    (a.sheet d).cantata (a.sheet d).mixer d.eval (W.o d.p d.eval).vocal
  playbill (d : Donor T.K) :
    (W.o d.p d.eval).vocal.Playbill (W.f.choir d.eval) (a.sheet d).mixer

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
