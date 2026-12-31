module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Recovery via lifting a quotient object
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open CategoryTheory DG Lab


variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue M} {p : Route ι κ}
  {g : A.seed.Rep V.C.Obj} {w : A.seed.Obj} {Y : V.C.Obj} {b : Y ⟶ g.obj w}

/-- To recover `b`, lift the arrow from the seed to its quotient. -/
theorem emerge {F} (t : A.Ticket m V p g 1 F)
    (i : (A.gen m).post F.h ≅ g.post (V.delay L p).h)
    {Q : (V.defer L p).C.Obj} {q : F.h.obj ((A.gen m).obj w) ⟶ Q}
    (tri : (V.defer L p).C.triCat.tri ((V.delay L p).h.map b ≫ i.inv.app w) q)
    {X : (A.sec m).C.Obj} (e : F.h.obj X ≅ Q)
    {u : (A.gen m).obj w ⟶ X} (hu : F.h.map u ≫ e.hom = q) :
    ∃ B f, Recover A m V p g w b (X := B) f := by
  obtain ⟨_,f,h⟩ := (A.sec m).C.triCat.fiber u
  subst q
  have s : (V.defer L p).C.triCat.tri (F.h.map f) (F.h.map u ≫ e.hom) :=
    (F.exact h).of_iso (.refl _) (.refl _) e
  obtain ⟨j,hj⟩ := s.fiber_iso tri
  refine ⟨_, f, _, t, i, j, ?_⟩
  rw [←hj]
  rw [Category.assoc,Category.assoc]
  have hi : i.inv.app w ≫ i.hom.app w = 𝟙 _ := congrArg (·.app w) i.inv_hom_id
  rw [hi,Category.comp_id]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
