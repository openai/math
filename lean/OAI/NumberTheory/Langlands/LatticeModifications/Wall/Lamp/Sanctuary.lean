module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Shrine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Cabinet

/-!
# City wealth by Temple ascent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Space Mint

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

private lemma through_cap {k : Type} [Field k] [GD.TempleAPI k]
    {X Y Z : Node k} {f}
    (g : GD.Map X.gd Y.gd f)
    (hits : Set.MapsTo (ptMap f) X.cap Y.cap)
    (u : Y.Map Z) (t : (Y.capIncl.trans u.map).Temple) :
    ((X.capIncl.trans g).trans u.map).Temple := by
  let v : X.closedCap.space ⟶ Y.closedCap.space :=
    { app := fun x => ⟨f.app x.1,map_mem_red f hits x.2⟩
      naturality := fun φ x => Subtype.ext (f.naturality φ x.1) }
  let m := (X.capIncl.trans g).lift (f := Y.closedCap.ι) v rfl
  exact (t.pre m).of_transform (.ofEq rfl rfl)

namespace Annual

variable {i : R.I} {a l : ℕ} {α : Type} [Finite α]
  {T : Node.Tower R.k (Years S a l)}
  (C : Annual E i α T)

def Hits : Prop :=
  ∀ y x, Set.MapsTo (ptMap (((C.z y).val x).M.special.map ≫
        (y.2.1.reed i α).openDry))
    ((C.z y).win x).view.cap (y.2.1.band i α)

variable [TempleReel R] [Subsingleton R.I] [GD.TempleAPI R.k] [ScanAPI R]
  (b : A.Body) (bright : S.Bright l)
  (r : C.cabinet.Ready) (hit : C.Hits)

include b bright r hit

lemma haven : C.city.Haven := by
  intro x X L pos
  obtain ⟨y,e,t⟩ := (TempleReel.step i bright α x).exists
  obtain ⟨Y,m,positive⟩ := r.advance b X e
  refine ⟨y,Y,m, ?_, ?_⟩
  · erw [← EPicR.pull_cls]
    exact positive pos
  · refine GD.TempleAPI.positive ?_ pos
    refine glint_temple b (x.2.1.reed_valid i α) ((C.z x).val X) _ ?_
    have k := through_cap (X := ((C.z y).win Y).view)
      (Y := y.2.1.node i α) ((C.z y).val Y).glint
      (hit y Y) ((S.reel i a l α).step e) t
    clear positive
    obtain ⟨_,_,g,h,rfl⟩ := m
    exact k.of_transform (h.glint.symm.pre ((C.z y).win Y).view.capIncl).transform.some

lemma wealthy [Finite σ] (v : E.Valid) : C.city.Wealthy where
  toFlourishes := r.flourishes b v
  haven := C.haven b bright r hit
  lights := fun {x} X => v.beacon b ((r.ready x).ok X)

end Annual
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
