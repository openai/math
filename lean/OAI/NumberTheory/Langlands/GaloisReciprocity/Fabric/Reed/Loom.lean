module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.BoardWire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tied
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI

/-!
# The loom

Assembly data through decks. Does not yet use any board besides
specifying its underlying fixed wire predicates.

We take validity of all inputs (`Kit`, `House`, `Loft`, etc.) as
standing, so that all looming is in a single context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} {A : T.Atlas} [Loft A]

def duplex (r s : Reed A) (c : Backdrop T) {S : Static} (b : MountOp S B.R) :
    Duplex (c.seat A) b where
  pair p i u v := r.Knot (X := b.spark i) s c (board c) p u v

structure Loom (c : Backdrop T) (A : T.Atlas) {S : Static} (b : MountOp S B.R)
    [House T] [Loft A] [c.Valid] [Braced b] where
  r : Side → Reed A
  valid (s) : (r s).Valid
  ne' : (r .low).y ≠ (r .high).y
  base : Surface c.sky S
  deck : Deck (c.seat A) b base
  law : base.SlotLaw
  good : deck.Good
  realized : (duplex (r .low) (r .high) c b).Realized deck

namespace Workshop
attribute [scoped instance] Loom.valid
end Workshop

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
