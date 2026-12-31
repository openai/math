module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CM
public import OAI.NumberTheory.Langlands.Cube.Rest
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.DG.ChangeCells
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits

namespace Test

open Cube

variable {ι : Type} (S : Test ι) {n : ℕ} (X : Vtx (n+1) ⥤ S.Packet)

theorem null_faces (i : Fin (n+1)) (h : ∀ b, S.null (tot (faceF i b ⋙ X))) :
    S.null (tot X) := by
  obtain ⟨_,t⟩ := Cube.tri i X
  exact S.thick_null.right ⟨_,_,t⟩ (h false) (h true)

variable [RoofLaw]

theorem null_tot_iff {Y Z : Vtx n ⥤ S.Packet}
    (f : Y ⟶ Z) (h : ∀ i, IsIso (S.gen.map (f.app i))) :
    S.null (tot Y) ↔ S.null (tot Z) := by
  have : IsIso (S.q.h.map ((totFunctor n S.Packet).map f)) :=
    cpx.isIso_along (tot Y) (tot Z).cell (tot Z).d (tot Z).d_zero (tot Z).d_sq
      f.app (fun _ _ => (naturality_delta ..).symm) S.q h
  let e := asIso (S.q.h.map ((totFunctor n S.Packet).map f))
  rw [S.null_iff,S.null_iff]
  exact ⟨fun z => z.of_iso e.symm, fun z => z.of_iso e⟩

theorem tri_rest (h : S.null (tot X)) :
    ∃ g : _ ⟶ S.q.ob (rest X), S.T.triCat.tri (S.gen.map (heel X)) g :=
  Cube.tri_rest X (D := S.T.triCat) S.q.h S.q.exact (S.null_iff.mp h)

/-- Given a triangle and an invertible square from its first arrow
to the heel of a null cube, the tip is isomorphic to the suffix. -/
theorem iso_rest (h : S.null (tot X))
    {U V W : S.T.Obj} {f : U ⟶ V} {g : V ⟶ W} (t : S.T.triCat.tri f g)
    (u : U ≅ S.gen.obj (X.obj (foot n false)))
    (v : V ≅ S.gen.obj (X.obj (foot n true)))
    (e : f ≫ v.hom = u.hom ≫ S.gen.map (heel X)) :
    Nonempty (W ≅ S.q.ob (rest X)) := by
  obtain ⟨_,z⟩ := S.tri_rest X h
  obtain ⟨w,_⟩ := (t.of_iso (g' := v.inv ≫ g) u v (.refl _) e).cone_iso z
  exact ⟨w⟩

variable {S} {p : S.Packet → Prop} {c : S.Tw.Obj → ℤ → Prop} {a : S.Packet}

/-- Use with e.g. `iso_rest`. -/
theorem ClearsColumns.vanish_of_iso (sol : S.ClearsColumns p c a)
    (hc : S.IsCert p c) (r : S.ResolvesOn p)
    {Y} {Z} (e : Nonempty (Z ≅ S.q.ob Y)) {i} (x : c Y (-i)) :
    Subsingleton ((S.T.hom (S.gen.obj a) Z).H i) := by
  let E := Linear.homCongr ℚ (.refl (S.gen.obj a))
    (TriCat.shift_iso (C := S.T.triCat) e.some i).some
  exact ⟨fun _ _ => (DGCat.Shift.targetTri S.T _ Z i).injective
    (E.injective ((sol.vanish hc r x).allEq _ _))⟩

end Test
end OAI.NumberTheory.Langlands.LatticeModifications
