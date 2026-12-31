module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.Cube.Apart
import OAI.NumberTheory.Langlands.DG.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test

open Cube

variable {ι : Type} (S : Test ι) [RoofLaw] {D : DGCat} [Stable D]

theorem cube_resolved (Y : Enh S.T D) {n} (X : Vtx n ⥤ S.Packet) (h : S.null (tot X)) :
    Resolved (D := D.triCat) (X ⋙ S.gen ⋙ Y.h) := by
  have z := Y.h.map_isZero (S.null_iff.mp h)
  have v := Cube.resolved_of_zero (D := D.triCat) X (S.q.h ⋙ Y.h)
    (fun {_ _ _ _ _} t => Y.exact (S.q.exact t)) z
  rw [← CategoryTheory.Functor.assoc (cpx.ι _)] at v
  exact v

theorem square_null (Y : Enh S.T D) (X : Vtx 2 ⥤ S.Packet) (h : S.null (tot X))
    (edge : ∀ {s t}, Edge s t → ∀ f : s ⟶ t, Y.h.map (S.gen.map (X.map f)) = 0)
    (s : Vtx 2) (hs : level s = 1) :
    IsZero (Y.ob (S.gen.obj (X.obj s))) :=
  (S.cube_resolved Y X h).apart edge s hs

end Test
end OAI.NumberTheory.Langlands.LatticeModifications
