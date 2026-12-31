module

public import OAI.NumberTheory.Langlands.AF.Hatch
public import OAI.NumberTheory.Langlands.Obs
public import OAI.NumberTheory.Langlands.VerdierDef
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.UltraFunctional

/-!
# Descent for cohomological observations
-/

namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory Limits
open scoped Ac

variable {C D : TriCat.{0}} {neg : C → Prop} {q : C ⥤ D}
    {E : Ac.{0}} [Abel E]

public lemma AF.Cohom.iso {F G : AF C.ac E} (h : F.Cohom) (e : AI F G) : G.Cohom := by
  intro _ _ _ f g t
  exact (h t).of_iso (e.app _) (e.app _) (e.app _)
    (e.natural (C.packMor f)) (e.natural (C.packMor g))

public lemma Fractions.hatch (h : Fractions neg q) (e : TriCat.Exact q) :
    e.af.Hatch where
  ess := by
    intro X
    obtain ⟨y,⟨i⟩⟩ := h.essSurj.mem_essImage X
    exact ⟨y, ⟨⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩⟩⟩
  span f := by
    obtain ⟨_,s,a,b,c⟩ := h.roof f.untri
    exact ⟨_,s,a,b.1,c⟩
  cancel {x y f g} i := by
    obtain ⟨_,s,b,c⟩ := h.cancel_src (f := f.untri) (g := g.untri) i
    exact ⟨_,s,b.1,c⟩

private noncomputable def atIso (F : AF D.ac E) {x y : D} (i : x ≅ y) :
    IsoA (F.sample x) (F.sample y) :=
  F.iso ⟨D.packMor i.hom, D.packMor i.inv, i.hom_inv_id, i.inv_hom_id⟩

omit [Abel E] in
private lemma sq {F : AF D.ac E} {x y a b : D} {f : x ⟶ y} {g : a ⟶ b}
    {i : x ≅ a} {j : y ≅ b} (e : f ≫ j.hom = i.hom ≫ g) :
    F.onTri f ≫ₐ (atIso F j).hom = (atIso F i).hom ≫ₐ F.onTri g :=
  (F.onTri_comp _ _).symm.trans ((congrArg F.onTri e).trans (F.onTri_comp _ _))

public lemma Fractions.cohom (h : Fractions neg q) (e : TriCat.Exact q) {F : AF D.ac E}
    (k : (e.af.seq F).Cohom) : F.Cohom := by
  intro _ _ _ f g t
  obtain ⟨_,_,_,_,_,i,j,o,t',s,u⟩ := h.triangleLift e t
  exact (k t').of_iso (atIso F i) (atIso F j) (atIso F o) (sq s) (sq u)

public lemma Fractions.cohomDesc (h : Fractions neg q) (e : TriCat.Exact q)
    {F : AF C.ac E} (k : F.Cohom)
    (w : ∀ ⦃X⦄, IsZero (q.obj X) → IsZeroA (F.sample X)) :
    ∃ G : AF D.ac E, G.Cohom ∧ Nonempty (AI (e.af.seq G) F) := by
  obtain ⟨G,⟨a⟩⟩ := (h.hatch e).desc (F := F) (by
    intro x y f iso
    obtain ⟨X,_,t⟩ := C.cone f.untri
    have z := (e t).iso₁_iff.mp ⟨iso⟩
    exact (k.monic t (w (((C.shift_neg_one X).map e).isZero_iff.mp z))).isIso (k.epic t (w z)))
  exact ⟨G, h.cohom e (k.iso a.symm), ⟨a⟩⟩

end OAI.NumberTheory.Langlands
