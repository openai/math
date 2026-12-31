module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale

/-!
# Direct assignment as ticket
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

theorem Lab.Venue.Passport.leg {V : Venue L} {W : Venue M} {p : Route ι κ}
    {F : V.C ⟶ W.C} {r} (f : V.Passport W p r F) :
    V.Leg W L (.id ι) p F r :=
  fun _ h => f.quotes h

namespace Scene.Points

variable {A : Scene L} {m : Seal.Mode} {V : Venue M}
    {p : Route ι κ} {g : A.seed.Rep V.C.Obj} {r} {F}
    [BookLaw] (f : A.Points m V p g r F) (a : (A.sec m).Staffed)
    (v : V.License L p)
include f a v

theorem ticket : A.Ticket m V p g r (F ≫ V.delay L p) :=
  ⟨⟨(A.gen m).postIso (F.hComp _) ≪≫ Graph.Rep.isoPost f.gen.some (V.delay L p).h⟩,
   (f.leg.delay v).shows a v.staffed⟩

theorem soldAt : A.SoldAt m V p g r := ⟨_, f.ticket a v⟩

theorem tender {y} (h : V.Through (p L.base) y) :
    A.Tender m V p g y (F.collect r y) :=
  ⟨_, _, f.ticket a v, v.collect_comp F r h⟩

end Scene.Points
end OAI.NumberTheory.Langlands.LatticeModifications
