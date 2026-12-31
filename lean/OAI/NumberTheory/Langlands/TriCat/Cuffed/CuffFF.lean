module

public import OAI.NumberTheory.Langlands.TriCat.CuffAPI
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
## Cuffed arrows reflect in full subcategories.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace TriCat

open CategoryTheory

variable {C D : TriCat.{0}} {X Y : C} {F : C ⥤ D} [F.Full] [F.Faithful]

lemma Cuffed.reflect_full {q : X ⟶ Y} (ex : Exact F)
    (h : Cuffed (F.map q)) : Cuffed q := by
  obtain ⟨_,_,r,Z,a,b,t,s,_⟩ := h
  obtain ⟨r,rfl⟩ := F.map_surjective r
  obtain ⟨A,i,u⟩ := C.cone r
  obtain ⟨B,j,v⟩ := C.fiber q
  obtain ⟨e,_⟩ := tri.cone_iso (ex u) t
  obtain ⟨d,_⟩ := s.fiber_iso (ex v)
  let w : A ≅ B := F.preimageIso (e ≪≫ d)
  have uw : C.tri r (i ≫ w.hom) := u.of_iso (Iso.refl _) (Iso.refl _) w
  exact ⟨_,_,_,_,_,_,uw,v,rfl,rfl⟩

lemma Cuffed.lower_full {A B : D} {r : A ⟶ B} (ex : Exact F)
    (i : F.obj X ≅ A) (j : F.obj Y ≅ B) (h : Cuffed r) :
    ∃ q, Cuffed q ∧ F.map q ≫ j.hom = i.hom ≫ r := by
  obtain ⟨q,e⟩ := F.map_surjective (i.hom ≫ r ≫ j.inv)
  refine ⟨q, reflect_full ex (h.of_iso i.symm j.symm ?_), by simp [e]⟩
  simp [e]

end TriCat
end OAI.NumberTheory.Langlands
