module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Sending a ticket along a house leg, retaining representatives

Similar to the Delay Shuttle (`../Shuttle`), but using
a leg *over the house prices themselves*. Thus we have quotes
mapping to the destination's open tube (not just via the incoming route),
so the band criterion also works on face deferrals.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG _root_.Filter Lab

namespace Lab.Venue.Leg

section

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {N : Lab κ} {V : Venue M} {W : Venue N} {p : Route ι κ}
    {F : V.C ⟶ W.C} (v : V.License L p) (w : W.License L p)
    (h : V.Leg W M (.id κ) (.id κ) F 1)

include h v

private theorem routeSend {z} (hz : z ∈ L.ctube) :
    (V.deferCat L p).Send (W.deferCat L p) id (fun _ => F) z z 1 := by
  refine Catalog.Send.of_quotes (t := fun _ => 1) tendsto_id one_pos
    tendsto_const_nhds (.of_forall fun _ => ?_) (.of_forall fun _ => h (v.safe.maps_closed hz))
  exact rfl

variable [BookLaw] [Price.InitialAPI]
include w

/-- Post a ticket that has given representatives, getting one with the
forwarded representatives. -/
theorem insert_of_tube (inc : M.tube ⊆ N.tube)
    {A : Scene L} {m : Seal.Mode} {g : A.seed.Rep V.C.Obj} {r f}
    (t : A.Ticket m V p g r f)
    {X Y} (s : VenueHelp.Ships V L p X (f.obj Y)) :
    ∃ f', A.Ticket m W p (g.post F.h) r f' ∧
      VenueHelp.Ships W L p (F.obj ∘ X) (f'.obj Y) := by
  let J := (V.deferCat L p).bup.send (W.deferCat L p).bup id (fun _ => F)
  have hz := L.tube_subset_ctube L.base_mem
  have a : (V.deferCat L p).bup.Admits (W.deferCat L p).bup id (fun _ => F) := by
    apply (routeSend v h hz).admits v.stock.inPrint w.stock.inPrint hz L.base_mem
    apply Catalog.SendBand.of_sends tendsto_id
    exact .of_forall fun _ => h.base.coarse v.bench w.bench
      (M.tube_subset_ctube M.base_mem) (inc M.base_mem) M.base_mem N.base_mem
  have via := a.via v.stock.inPrint.valid w.stock.inPrint.valid
  have leg : (V.defer L p).Leg (W.defer L p) L (.id ι) (.id ι) J 1 :=
    fun _ e => (routeSend v h e).quotes v.stock.inPrint w.stock.inPrint e e via
  have sq : V.delay L p ≫ J = F ≫ W.delay L p := by
    apply (via.after (V.exec_delay L p)).unique
    exact Eq.ndrec ((W.exec_delay L p).pre F)
      (motive := fun q => (W.deferCat L p).bup.Exec q _) (funext fun _ =>
        (Category.comp_id F).trans (Category.id_comp F).symm)

  refine ⟨f ≫ J, ?_, ?_⟩
  · have u := t.post (leg.shows v.staffed w.staffed)
    rw [mul_one] at u
    exact u.of_iso (g.postIso (((V.delay L p).hComp J).symm ≪≫
      eqToIso (congrArg DMap.h sq) ≪≫ F.hComp (W.delay L p)))
  · obtain ⟨x,rfl,k⟩ := s
    let y : (W.deferCat L p).bup.pre.Obj := ⟨_,a.bulk _ x.2⟩
    exact ⟨y,rfl,⟨(via.obj x y (fun _ => ⟨Iso.refl _⟩)).some.symm ≪≫
      J.h.mapIso k.some ≪≫ (f.objComp J Y).symm⟩⟩

end

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {V W : Venue M} {p : Route ι κ}
    {F : V.C ⟶ W.C} (v : V.License L p) (w : W.License L p)
    (h : V.Leg W M (.id κ) (.id κ) F 1)

variable [BookLaw] [Price.InitialAPI]
include v w h

theorem insert
    {A : Scene L} {m : Seal.Mode} {g : A.seed.Rep V.C.Obj} {r f}
    (t : A.Ticket m V p g r f)
    {X Y} (s : VenueHelp.Ships V L p X (f.obj Y)) :
    ∃ f', A.Ticket m W p (g.post F.h) r f' ∧
      VenueHelp.Ships W L p (F.obj ∘ X) (f'.obj Y) :=
  insert_of_tube v w h subset_rfl t s

end Lab.Venue.Leg
end OAI.NumberTheory.Langlands.LatticeModifications
