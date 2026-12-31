module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Entry as a vehicle -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG _root_.CategoryTheory

variable {σ τ : Type} {L : Lab σ} {M : Lab τ}

open VenueHelp

lemma VenueHelp.ships_delay (V : Venue M) (L : Lab σ) (p : Route σ τ) (Y) :
    Ships V L p (fun _ => Y) ((V.delay L p).obj Y) := by
  have bh : (V.deferCat L p).bup.Bulk (fun _ => Y) := by
    obtain ⟨a,b,w⟩ := (V.P.price M.base).bounded Y
    exact ⟨⟨a,b, .of_forall fun _ => w⟩, ((V.deferCat L p).bid L.base 0 Y).m,
      .of_forall fun _ => le_rfl⟩
  exact ⟨⟨_,bh⟩, rfl, ⟨((V.exec_delay L p).obj Y _ (fun _ => ⟨DMap.objId _ _⟩)).some.symm⟩⟩

namespace Scene
variable {P : Scene L} {m : Seal.Mode} {V : Venue M}
  {p : Route σ τ} {g : P.seed.Rep V.C.Obj} {k : ℝ} {X X' : (P.sec m).C.Obj}

lemma Vehicle.before {Y} (h : P.Vehicle m V p g k X Y) (i : X' ≅ X) :
    P.Vehicle m V p g k X' Y :=
  let ⟨F,t,a,e,⟨j⟩⟩ := h
  ⟨F,t,a,e,⟨j ≪≫ F.h.mapIso i.symm⟩⟩

theorem Points.call [BookLaw] (a : (P.sec m).Staffed) (v : V.License L p)
    {F} (f : P.Points m V p g k F) (X) :
    P.Vehicle m V p g k X (fun _ => F.obj X) :=
  let ⟨_,e,⟨i⟩⟩ := ships_delay V L p (F.obj X)
  ⟨_,f.ticket a v,_,e,⟨i ≪≫ (DMap.objComp ..).symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
