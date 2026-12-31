module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# The heart in the additive category interface

At floor `p`, objects are the band `(p,p+1]`. For
`X : P.heart p`, use `X.1`, `X.2` to access object and property.
For morphisms use `f.unheart`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject Ac

variable {C : TriCat.{0}} (P : Cuts C)

namespace Cuts

lemma ioc_zero (a b : ℝ) : P.Ioc a b 0 :=
  ⟨P.high_zero _ (isZero_zero _), P.low_zero _ (isZero_zero _)⟩

lemma ioc_biprod {a b} {X Y : C} (x : P.Ioc a b X) (y : P.Ioc a b Y) :
    P.Ioc a b (X ⊞ Y) :=
  ⟨P.high_ext (C.biprod_tri X Y).ext x.1 y.1,
    P.low_ext (C.biprod_tri X Y).ext x.2 y.2⟩

/-- Heart at floor `p`. -/
def heart (p : ℝ) : Ac where
  Carrier := {X : C // P.Ioc p (p+1) X}
  Hom X Y := X.val ⟶ Y.val
  id X := 𝟙 X.val
  seq f g := f ≫ g
  id_seq := Category.id_comp
  seq_id := Category.comp_id
  seq_assoc := Category.assoc
  add_seq := Preadditive.add_comp _ _ _
  seq_add := Preadditive.comp_add _ _ _
  zero := ⟨0, P.ioc_zero ..⟩
  id_zero := (isZero_zero C).eq_of_src _ _
  plus X Y := ⟨_, P.ioc_biprod X.property Y.property⟩
  fst := biprod.fst
  snd := biprod.snd
  inl := biprod.inl
  inr := biprod.inr
  inl_fst _ _ := biprod.inl_fst
  inl_snd _ _ := biprod.inl_snd
  inr_fst _ _ := biprod.inr_fst
  inr_snd _ _ := biprod.inr_snd
  total _ _ := biprod.total

def heartIncl (p : ℝ) : AF (P.heart p) C.ac where
  obj X := C.pack X.1
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

end Cuts

variable {P} {p : ℝ} {X Y Z : P.heart p}

namespace Mor

def unheart (f : Mor X Y) : X.1 ⟶ Y.1 := f
def heart (f : X.1 ⟶ Y.1) : Mor X Y := f

lemma unheart_inj {f g : Mor X Y} (h : f.unheart = g.unheart) : f = g := h

@[simp] lemma unheart_heart (f : X.1 ⟶ Y.1) :
    (heart f : Mor X Y).unheart = f := rfl

@[simp] lemma unheart_seq (f : Mor X Y) (g : Mor Y Z) :
    (f ≫ₐ g).unheart = f.unheart ≫ g.unheart := rfl

@[simp] lemma unheart_aid (X : P.heart p) : (aid X).unheart = 𝟙 _ := rfl

@[simp] lemma unheart_zero : (0 : Mor X Y).unheart = 0 := rfl

@[simp] lemma unheart_add (f g : Mor X Y) : (f+g).unheart = f.unheart + g.unheart := rfl

end Mor

def IsoA.unheart (e : IsoA X Y) : X.1 ≅ Y.1 :=
  ⟨e.hom.unheart, e.inv.unheart, e.hom_inv, e.inv_hom⟩

def IsoA.heart (e : X.1 ≅ Y.1) : IsoA X Y :=
  ⟨.heart e.hom, .heart e.inv, e.hom_inv_id, e.inv_hom_id⟩

namespace Cuts

variable {D : TriCat.{0}} {Q : Cuts D} {q : ℝ}

/-- Restrict an additive functor mapping hearts into hearts. -/
def heartAF (F : C ⥤ D) [F.Additive]
    (h : ∀ ⦃X⦄, P.Ioc p (p+1) X → Q.Ioc q (q+1) (F.obj X)) :
    AF (P.heart p) (Q.heart q) where
  obj X := ⟨_, h X.2⟩
  map f := .heart (F.map f.unheart)
  map_aid _ := F.map_id _
  map_seq f g := F.map_comp f.unheart g.unheart
  map_add f g := F.map_add (f := f.unheart) (g := g.unheart)

end Cuts
end OAI.NumberTheory.Langlands
