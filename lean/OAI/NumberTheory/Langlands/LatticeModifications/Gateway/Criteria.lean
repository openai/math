module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gateway.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Priest
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure

/-!
# Criteria for deployment

Day context, concrete instances. For final assemblies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gateway

open Supply Plaza Wall
open scoped AG.Concrete Concrete
set_option autoImplicit false

variable [DayKit] [Reamp.{0}] (t : Day)
    {I : Type} {U : UFrame I}
    (H : Plaza.Station t.W U) (C : Worth.Patch t.S)
    (J : t.S.Leg → Bool) (m : t.S.Emb → ℕ)
    {c : (H.g.shape H.g.base).Center} {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
    (j : c.Jamboree z s q)

structure Common : Prop where
  serves : H.Serves t.d t.r C
  direct : Direct H.g J m
  marco : Marco H.salon j

structure Broad : Prop extends Common t H C J m j where
  premium : H.Premium t.d t.r C

structure Slim (F : Face) (K : Set t.S.clock.Color) : Prop extends Common t H C J m j where
  festival : H.salon.flare.Festival t.r
  outer : H.Outer t.d F K
  thin : H.p.Thin H.F F

structure Ready : Prop extends Broad t H none J m j where
  full : H.Full t.d t.r

end OAI.NumberTheory.Langlands.LatticeModifications.Gateway
