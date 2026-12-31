module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Audit

/-!
# Inspection on core generators
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}
variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {K' : Ac.{0}} [Tensor K'] {I' J' : Type}
variable {D' : Type} [AddCommGroup D'] {e' : D' → Prop}
variable {x' : Lot K' I'} {y' : Lot K' J'}
variable {b' : x'.U.Branch y'.U} {P' : Projector x' y' b'}

variable {κ : Type} {M : Lab κ} {n : Seal.Mode} {A' : Screen x' e' M} {B' : Screen y' e' M}
variable {f : (A.sec m).C ⟶ (B.sec m).C} {f' : (A'.sec n).C ⟶ (B'.sec n).C}
variable {g : Graph.Map (x.core.seeds e) (x'.core.seeds e')}
    {g' : Graph.Map (y.core.seeds e) (y'.core.seeds e')}

/-- Compare paths out of the core, using a relay through core comparisons.
Allows a tail to a recipient, e.g. a book. -/
def inspect
    {ad : P.Admits} {ad' : P'.Admits}
    (a : (ad.signal e).Carry ((A.key m).post f.h) (B.key m))
    (a' : (ad'.signal e').Carry ((A'.key n).post f'.h) (B'.key n))
    (meld : ((ad.signal e).push g').Meld ((ad'.signal e').pull g))
    {V : DGCat.{0}} {k : (B.sec m).C ⟶ V} {k' : (B'.sec n).C ⟶ V}
    (i : (B.key m).post k.h ≅ ((B'.key n).pre g').post k'.h) :
    (A.key m).post (f ≫ k).h ≅ ((A'.key n).pre g).post (f' ≫ k').h :=
  Signal.Carry.meld meld
    ((((a.post k.h).left ((A.key m).postIso (f.hComp k))).right
      (Y' := ((B'.key n).post k'.h).pre g') i.symm).push)
    (((a'.post k'.h).left ((A'.key n).postIso (f'.hComp k'))).pull g)

def inspectSquare
    {ad : P.Admits} {ad' : P'.Admits}
    (a : (ad.signal e).Carry ((A.key m).post f.h) (B.key m))
    (a' : (ad'.signal e').Carry ((A'.key n).post f'.h) (B'.key n))
    (meld : ((ad.signal e).push g').Meld ((ad'.signal e').pull g))
    {F : (A.sec m).C ⟶ (A'.sec n).C} {G : (B.sec m).C ⟶ (B'.sec n).C}
    (p : (A.key m).post F.h ≅ (A'.key n).pre g)
    (q : (B.key m).post G.h ≅ (B'.key n).pre g') :
    (A.key m).post (f ≫ G).h ≅ (A.key m).post (F ≫ f').h :=
  Signal.Carry.meld meld
    ((((a.post G.h).left ((A.key m).postIso (f.hComp G))).right q.symm).push)
    ((a'.pull g).left ((A.key m).postIso (F.hComp f') ≪≫ Graph.Rep.isoPost p f'.h))

lemma Emits.audit {r r'}
    (a : P.Emits m A B r f) (d : A.Detects m) (a' : P'.Emits n A' B' r' f')
    (meld : ((a.admits.signal e).push g').Meld ((a'.admits.signal e').pull g))
    {X : (x.seeds e).Rep (A'.sec n).C.Obj} {Y : (y.seeds e).Rep (B'.sec n).C.Obj}
    (p : X.pre (x.take e) ≅ (A'.key n).pre g)
    (q : Y.pre (y.take e) ≅ (B'.key n).pre g') :
    A.scene.CheckAcross m X B.scene m Y f f' := by
  intro V h k i
  apply d
  exact inspect a.carries.some a'.carries.some meld
    (Graph.Rep.isoPre i _ ≪≫ Graph.Rep.isoPost q h.h) ≪≫
    Graph.Rep.isoPost p.symm _

lemma Emits.triangle
    {L' : Type} {z : Lot K L'} {C : Screen z e L}
    {c : y.U.Branch z.U}
    {Q : Projector y z c} {R : Projector x z (b.trans c)}
    {g h r s t}
    (d : A.Detects m)
    (cp : ∀ ⦃w⦄, w ∈ L.tube → m.Complete ((C.sec m).P.price w))
    (chain : P.scope.Chains Q.scope R.scope)
    (share : Q.Shares)
    (a : P.Emits m A B r f) (b : Q.Emits m B C s g) (c : R.Emits m A C t h) :
    f ≫ g = h :=
  d.unique cp (r := r*s) (fun _ hw => (a.shows hw).trans (b.shows hw)) c.shows
    (Signal.Carry.triangle chain share (a.post g) b.carries.some c.carries.some)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
