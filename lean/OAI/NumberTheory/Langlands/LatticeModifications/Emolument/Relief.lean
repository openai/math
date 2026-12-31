module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

/-!
# Relief

Marker authentication by a closed-form criterion. It appeals only to the
arrow of **packets**, not e.g. to a choice of enhancement lifting it.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

variable {ι : Type} {S : Test ι} (m : S.Push)

/-- Coherent version of the packet move *in packets* (viewed as a linear
category concentrated in degree zero). -/
def Expression (β : (lin S.Packet).eta ⟶ m.move.lin) : Prop :=
  ∀ a : S.Packet, atV β a = (lin.ι _).map (m.s.app a)

/-- Criterion purely on packets: upon restricting the article to
packets and applying it to the packet move, zero.
**Enhanced**, i.e. zero of the whole arrow, not just pointwise. -/
def Dark {C : DGCat.{0}} (X : (S.Rep C).Obj) : Prop :=
  ∃ β, Expression m β ∧ postMap (X.comp S.embed) β = 0

/-- Two arrows are the same up to isomorphism of their targets only. -/
def Trim {A : Type*} [Category* A] {x y z t : A} (f : x ⟶ y) (g : z ⟶ t) : Prop :=
  ∃ (e : x = z) (i : y ≅ t), f ≫ i.hom = eqToHom e ≫ g

/-- Intrinsic criterion for an arrow out of an article: restricting
the arrow to packets is just applying the article to the packet move
(enhanced), up to target isomorphism. -/
def Expressed {C : DGCat.{0}} {X Y : (S.Rep C).Obj} (f : X ⟶ Y) : Prop :=
  ∃ β, Expression m β ∧ Trim (preMap S.embed f) (postMap (X.comp S.embed) β)

/-- The marked arrow (up to isomorphism of the target), and in particular
its vanishing, are intrinsic. -/
class ReliefLaw : Prop where
  expression {ι : Type} {S : Test ι} (m : S.Push) : ∃! β, Expression m β
  expressed {ι : Type} {S : Test ι} (m : S.Push) {C : DGCat.{0}} [Stable C]
    {X Y : (S.Rep C).Obj} (f : X ⟶ Y) :
      Expressed m f ↔ Trim f ((m.mark C).arrow X)
  dark {ι : Type} {S : Test ι} (m : S.Push) {C : DGCat.{0}} [Stable C]
    (X : (S.Rep C).Obj) : Dark m X ↔ (m.mark C).arrow X = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
