module

public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import OAI.NumberTheory.Langlands.Ac

/-!
# Additive-category interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject Ac

namespace TriCat

variable (C : TriCat.{0})

/-- The additive category under a small triangle category. -/
def ac : Ac where
  Carrier := C
  Hom X Y := X ⟶ Y
  id X := 𝟙 X
  seq f g := f ≫ g
  id_seq := Category.id_comp
  seq_id := Category.comp_id
  seq_assoc := Category.assoc
  add_seq := Preadditive.add_comp _ _ _
  seq_add := Preadditive.comp_add _ _ _
  zero := 0
  id_zero := (isZero_zero C).eq_of_src _ _
  plus X Y := X ⊞ Y
  fst := biprod.fst
  snd := biprod.snd
  inl := biprod.inl
  inr := biprod.inr
  inl_fst _ _ := biprod.inl_fst
  inl_snd _ _ := biprod.inl_snd
  inr_fst _ _ := biprod.inr_fst
  inr_snd _ _ := biprod.inr_snd
  total _ _ := biprod.total

/-- Convert object into `C.ac`. -/
def pack (X : C) : C.ac := X

/-- Convert object out of `C.ac`. -/
def unpack (X : C.ac) : C := X

def packMor {X Y : C} (f : X ⟶ Y) : Mor (C.pack X) (C.pack Y) := f

end TriCat

variable {C D : TriCat.{0}}

namespace Mor

variable {X Y Z : C.ac}

def untri (f : Mor X Y) : C.unpack X ⟶ C.unpack Y := f

lemma untri_inj {f g : Mor X Y} (h : f.untri = g.untri) : f = g := h

@[simp] lemma untri_seq (f : Mor X Y) (g : Mor Y Z) :
    (f ≫ₐ g).untri = f.untri ≫ g.untri := rfl

@[simp] lemma untri_aid (X : C.ac) : (aid X).untri = 𝟙 _ := rfl

@[simp] lemma untri_zero : (0 : Mor X Y).untri = 0 := rfl

@[simp] lemma untri_add (f g : Mor X Y) : (f+g).untri = f.untri + g.untri := rfl

end Mor

def IsoA.untri {X Y : C.ac} (e : IsoA X Y) : C.unpack X ≅ C.unpack Y :=
  ⟨e.hom.untri, e.inv.untri, e.hom_inv, e.inv_hom⟩

namespace TriCat

/-- An additive functor on triangle categories, as an AC functor. -/
def af (F : C ⥤ D) [F.Additive] : AF C.ac D.ac where
  obj X := D.pack (F.obj (C.unpack X))
  map f := D.packMor (F.map f.untri)
  map_aid _ := F.map_id _
  map_seq f g := F.map_comp f.untri g.untri
  map_add f g := F.map_add (f := f.untri) (g := g.untri)

def Exact.af {F : C ⥤ D} (h : Exact F) : AF C.ac D.ac :=
  @TriCat.af C D F h.additive

end TriCat
end OAI.NumberTheory.Langlands
