module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-! # Mosaic templates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open Mosaic

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  (l : c.a.Levels) (g : c.a.Bases F.W)

lemma z_tag (i : R.I) (j) (h : C.tag ⟨i,j⟩ = t) :
    (C.tags i).z j = t.z := h ▸ (rfl : (C.tags i).z j = (C.tag ⟨i,j⟩).z)

/-- Exact template over the standard vertex. -/
def mint : C.Strings :=
  c.unary (f := fun i => (C.tags i).String)
    (c.a.strike l (C.tags c.i) t.z (fun _ => z_tag C t _ _ (h _)) g).string

lemma mint_lat (v) :
    (c.mint C t h l g c.i).lat v =
      Coset.mk F.W (c.a.face l (c.a.sendBases (algebraMap F.W F.Frame) g) t.z v) :=
  c.a.strike_lat ..

lemma mint_zero : (c.mint C t h l g c.i).lat 0 = Coset.mk F.W 1 := by
  rw [mint_lat,face_zero]

lemma mint_last : (c.mint C t h l g c.i).lat (Fin.last _) = Coset.mk F.W 1 := by
  rw [mint_lat,face_last]

lemma mint_boundary (e) (v) (hv : c.a.Boundary e v) :
    ((c.mint C t h l g c.i).lat v).sub e =
      Columns.span F.W (dial t.z (fun _ => exponent c.profile.word e v)) := by
  rw [mint_lat, Coset.sub_mk, face_boundary _ _ _ _ _ _ hv]

lemma mint_vertex (b : c.a.Block) (v) {d} (hd : (c.a.idxs l).Exponents d) :
    ((c.mint C t h l g c.i).lat (b.val.vertex v)).sub b.val.factor =
      Columns.span F.W (send (algebraMap F.W F.Frame) (g b) *
        dial t.z (d (b.val.vertex v) b.val.factor)) := by
  rw [mint_lat,Coset.sub_mk,face_vertex _ _ _ _ b _ hd]
  change Columns.span _ (_ * (send (algebraMap F.W F.Frame) (g b))⁻¹) = _
  rw [← map_inv]
  exact Columns.span_mul_map ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
