module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.PlaceActual
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage

/-!
# Arithmetic deployment syntax

Low definitions shared by P4 and P5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] [HaveSun]

structure Vestibule (S : FieldSetup F) where
  B : Base
  [full : B.R.Full]
  [slope : SlopeTensor B.R]
  [regular : B.Regular]
  [grouping : B.R.Grouping]
  [groupEval : B.R.GroupingEval]
  P : PlaceTower
  K : LabelKit
  R : RateAtlas K
  f : Festival B P R
  /-- A specific Central structure; not an instance. -/
  center (p : Nat.Primes) : (B.prime p).Central

attribute [instance] Vestibule.full Vestibule.slope Vestibule.regular
  Vestibule.grouping Vestibule.groupEval

variable [GenericKit.{0}] {S : FieldSetup F}

namespace Vestibule

open CategoryTheory.Langlands

variable (W : Vestibule S)

abbrev gears := W.f.gears S.chassis

abbrev bg : Backdrop where
  N := W.B.R.N
  K := W.K
  rates := W.R
  gears := W.gears
  rep := W.f.rep

abbrev fleet [VelocityKit.{0}] (p : Nat.Primes) :=
  letI := W.center p
  W.f.fleet p

variable (p : Nat.Primes) (e : (W.B.prime p).Eval)

abbrev fiber := W.f.sky.fiber e
abbrev chorus := W.f.choir e

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {V : TFun W.B.R.N (FB C)}

/-- Outpost with a given functor (before representing it via a Landing). -/
abbrev post [Subsingleton (Eval C)] (v : Vocal (W.f.rep.seq V.core) (W.fiber p e)) :
    Outpost W.bg where
  p := p
  C := C
  cast := V
  tuner := W.f.tuner
  geo := W.fiber p e
  choir := W.chorus p e
  vocal := v

abbrev vocalist (v : Vocal (W.f.rep.seq V.core) (W.fiber p e)) : Vocalist W.R p C :=
  ⟨W.f.tuner, W.fiber p e, W.chorus p e, _, v⟩

end
end Vestibule

variable [Wires.ExtensionKit.{0, 0}]

/-- An arithmetic world, with an actual actor for each prime + evaluation. -/
structure Atrium (S : FieldSetup F) extends Vestibule S where
  venue (p : Nat.Primes) (e : (B.prime p).Eval) : Place.Podium toVestibule.bg
  vocal (p : Nat.Primes) (e : (B.prime p).Eval) :
    Vocal (f.rep.seq (venue p e).cast.core) (toVestibule.fiber p e)

namespace Atrium
variable (W : Atrium S)
variable (p : Nat.Primes) (e : (W.B.prime p).Eval)

abbrev act : Place.Actual W.bg p where
  toPodium := W.venue p e
  tuner := W.f.tuner
  geo := W.fiber p e
  choir := W.chorus p e
  vocal := W.vocal p e

/-- `(W.act p e).outpost` with transparent projections. -/
abbrev o : Outpost W.bg :=
  W.post p e (V := (W.act p e).cast) (W.vocal p e)

abbrev singer := W.vocalist p e (V := (W.act p e).cast) (W.vocal p e)

/-- Predicate for Camp etc.: any actual outpost. -/
inductive active : Outpost W.bg → Prop
  | mk (p : Nat.Primes) (e : (W.B.prime p).Eval) : active (W.o p e)

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
