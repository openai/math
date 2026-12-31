module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IgniteBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-!
# Triangle on core keys at the functor level
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}
variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}

variable [SealLaw]

lemma Screen.Dense.scene (d : A.Dense m) :
    A.scene.Dense m (x.take e) := by
  obtain ⟨u,k,i⟩ := d.restrict
  have eq := (d.ready.pre (x.take e)).unique (fun _ hz => d.ready.complete m hz)
    (d.ready.crop m (x.take e)) k
  unfold Scene.Dense
  exact eq ▸ i

variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

namespace Projector

abbrev Emits.Carries {r f} (a : P.Emits m A B r f) :=
  (a.admits.signal e).Carry ((A.key m).post f.h) (B.key m)

set_option backward.isDefEq.respectTransparency false in
lemma Emits.triple
    {L' : Type} {z : Lot K L'} {C : Screen z e L}
    {c : y.U.Branch z.U}
    {Q : Projector y z c} {R : Projector x z (b.trans c)}
    {f g h r s t}
    (d : A.Dense m)
    (cp : ∀ ⦃w⦄, w ∈ L.tube → m.Complete ((C.sec m).P.price w))
    (chain : P.scope.Chains Q.scope R.scope)
    (share : Q.Shares)
    (a : P.Emits m A B r f) (b : Q.Emits m B C s g) (c : R.Emits m A C t h)
    (u : a.Carries) (v : b.Carries) (w : c.Carries) :
    ∃ i : (f.h ⋙ g.h) ≅ h.h, ∀ k,
      i.hom.app ((A.key m).obj k) ≫ (w.iso k).hom =
        g.h.map (u.iso k).hom ≫ (v.iso _).hom := by
  let e := Signal.Carry.triangle chain share
    ((u.post g.h).left ((A.key m).postIso (f.hComp g))) v w
  obtain ⟨i,hi⟩ := d.scene.iso_small d.ready cp (a := r*s)
    (fun _ hz => (a.shows hz).trans (b.shows hz)) c.shows e
  refine ⟨(f.hComp g).symm ≪≫ i, fun k => ?_⟩
  have hk : i.hom.app ((A.key m).obj k) =
      (((f.hComp g).hom.app _ ≫ g.h.map (u.iso k).hom) ≫ (v.iso _).hom) ≫ (w.iso k).inv :=
    hi k
  simp [hk]

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
