module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Suffix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Course

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


variable {n : ℕ}

abbrev front (b : Bool) (v : Vtx n) : Vtx (n+1) := Fin.cons b v

lemma tail_front (b : Bool) (v : Vtx n) : Fin.tail (front b v) = v := rfl

lemma front_eq (b : Bool) (v : Vtx n) : front b v = face 0 b v := by
  simp [front,face]


@[instance_reducible]
def prepend (b : Bool) : Vtx n ⥤ Vtx (n+1) where
  obj := front b
  map f := Cube.hom (by rw [front_eq,front_eq]; exact (face_le ..).mpr ⟨le_rfl,Cube.le f⟩)

lemma prepend_eq (b : Bool) : prepend (n := n) b = faceF 0 b :=
  CategoryTheory.Functor.ext (front_eq b) (fun _ _ _ => Cube.uniq ..)

lemma over : front false (⊥ : Vtx n) ≤ front true ⊥ := by
  rw [front_eq,front_eq]; exact (face_le ..).mpr ⟨by decide,le_rfl⟩

section
variable (S : Test ι) (X : Vtx (n+1) ⥤ S.Packet)

lemma null_prepend (p : ∀ b, S.null (tot (prepend b ⋙ X))) : S.null (tot X) :=
  S.null_faces X 0 fun b => prepend_eq b ▸ p b

lemma suffix_iso [RoofLaw] (z : S.null (tot X)) {A B D} {f g}
    (t : S.T.triCat.tri (f : A ⟶ B) (g : B ⟶ D))
    (p : ∃ (u : A ≅ S.gen.obj (X.obj (front false ⊥)))
      (v : B ≅ S.gen.obj (X.obj (front true ⊥))),
      f ≫ v.hom = u.hom ≫ S.gen.map (X.map (Cube.hom over))) :
    Nonempty (D ≅ S.q.ob (rest X)) := by
  have aux (a b : Vtx (n+1)) (k : a ≤ b)
      (ha : a = foot n false) (hb : b = foot n true)
      (u : A ≅ S.gen.obj (X.obj a)) (v : B ≅ S.gen.obj (X.obj b))
      (g : f ≫ v.hom = u.hom ≫ S.gen.map (X.map (Cube.hom k))) :
      Nonempty (D ≅ S.q.ob (rest X)) := by
    subst a b
    exact S.iso_rest X z t u v g
  obtain ⟨u,v,g⟩ := p
  exact aux _ _ over (front_eq _ _) (front_eq _ _) u v g

end

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
