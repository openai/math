module

public import OAI.NumberTheory.Langlands.Fock.Portal
public import OAI.NumberTheory.Langlands.DG.Bia
import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
Extending a family in a first variable provided the desired slices
exist; we'll compare on a family of monitors jointly seeing all
transformations under consideration.
-/

@[expose] public section
noncomputable section

open CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.DG.Bia

variable {A B C : DGCat.{0}}

@[instance_reducible]
def table (m : Bia A B C) : Enh A (B ⇉ C) := (curry ..).obj m

theorem table_surjective :
    Function.Surjective (table (A := A) (B := B) (C := C)) :=
  fun f => ⟨(uncurry ..).obj f, congrArg (fun g => Strict.obj g f) (curry_uncurry ..)⟩

theorem table_ob (m : Bia A B C) (x) : m.table.ob x = m.left x := rfl

theorem table_map (m : Bia A B C) {x y : A.Obj} (f : x ⟶ y) (z : B.Obj) :
    atV (m.table.h.map f) z = (m.right z).h.map f := by
  obtain ⟨a, rfl⟩ := A.π_surjective f
  exact atV_curry_arm m (A.arrow_single a) z

end OAI.NumberTheory.Langlands.DG.Bia

namespace OAI.NumberTheory.Langlands.Fock

open DG

section

variable {E S D : Type} [Category.{0} E] [Category.{0} S] [Category.{0} D] {I : Type}
    [Preadditive E] [Preadditive S] [Preadditive D]
    (F : E → S) (H : I → S ⥤ D) (G : I → E ⥤ D)
    [∀ i, (H i).Additive] [∀ i, (G i).Additive]
    (d : ∀ i x, (H i).obj (F x) ≅ (G i).obj x)

theorem monitor_family
    (inj : ∀ x y (α β : F x ⟶ F y), (∀ i, (H i).map α = (H i).map β) → α = β)
    (lift : ∀ x y (f : x ⟶ y), ∃ α : F x ⟶ F y, ∀ i,
      (H i).map α ≫ (d i y).hom = (d i x).hom ≫ (G i).map f) :
    ∃ (L : E ⥤ S) (_ : L.Additive) (e : ∀ x, L.obj x ≅ F x),
      ∀ x y (f : x ⟶ y) i,
        (H i).map (L.map f) ≫ (H i).map (e y).hom ≫ (d i y).hom =
        (H i).map (e x).hom ≫ (d i x).hom ≫ (G i).map f := by
  choose a h using lift
  let L : E ⥤ S := {
    obj := F
    map := a _ _
    map_id x := by
      refine inj _ _ _ _ fun i => (cancel_mono (d i x).hom).mp ?_
      rw [h, (G i).map_id, (H i).map_id, Category.id_comp, Category.comp_id]
    map_comp {x y z} f g := by
      refine inj _ _ _ _ fun i => (cancel_mono (d i z).hom).mp ?_
      rw [h, Functor.map_comp, Functor.map_comp, Category.assoc _ _ (d i z).hom, h,
        ← Category.assoc _ (d i y).hom, h, Category.assoc]
  }
  have ad : L.Additive :=
    ⟨fun {x y} f g => by
      change a x y (f + g) = a x y f + a x y g
      refine inj _ _ _ _ fun i => (cancel_mono (d i y).hom).mp ?_
      rw [h, Functor.map_add, Functor.map_add, Preadditive.add_comp, h, h, Preadditive.comp_add]⟩
  refine ⟨L, ad, fun x => Iso.refl (F x), fun x y f i => ?_⟩
  simp only [L, Iso.refl_hom, (H i).map_id, Category.id_comp]
  exact h x y f i

end

variable {A B C D : DGCat.{0}} [Stable C]
    {E : Ac.{0}} {j : E ⥤ A.Obj} {I : Type}

theorem Portal.bia (p : Portal j) (F : E → Enh B C) (v : I → B.Obj)
    (P : C.Obj ⥤ D.Obj) [P.Additive] (G : I → E ⥤ D.Obj) [∀ i, (G i).Additive]
    (d : ∀ x i, P.obj ((F x).ob (v i)) ≅ (G i).obj x)
    (n : ∀ x y, (B ⇉ C).NoNeg (F x) (F y))
    (inj : ∀ x y (α β : F x ⟶ F y),
      (∀ i, P.map (atV α (v i)) = P.map (atV β (v i))) → α = β)
    (lift : ∀ x y (f : x ⟶ y), ∃ α : F x ⟶ F y, ∀ i,
      P.map (atV α (v i)) ≫ (d y i).hom = (d x i).hom ≫ (G i).map f) :
    ∃ (m : Bia A B C) (e : ∀ x, m.left (j.obj x) ≅ F x), ∀ x y (f : x ⟶ y) i,
      P.map ((m.right (v i)).h.map (j.map f)) ≫ P.map (atV (e y).hom (v i)) ≫ (d y i).hom =
      P.map (atV (e x).hom (v i)) ≫ (d x i).hom ≫ (G i).map f := by
  let H (i : I) := (vert C (K := B.bar) (v i)).h ⋙ P
  obtain ⟨L,add,e,k⟩ := monitor_family F H G (fun i x => d x i) inj lift
  obtain ⟨t,⟨z⟩⟩ := p.lift L (fun x y => (n x y).of_iso (e x).symm (e y).symm)
  obtain ⟨m,rfl⟩ := Bia.table_surjective t
  refine ⟨m, fun x => z.symm.app x ≪≫ e x, fun x y f i => ?_⟩
  rewrite [← m.table_map]
  change (H i).map ((j ⋙ m.table.h).map f) ≫
    (H i).map (z.inv.app y ≫ (e y).hom) ≫ (d y i).hom =
    (H i).map (z.inv.app x ≫ (e x).hom) ≫ (d x i).hom ≫ _
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc _ (z.inv.app y),
    z.inv.naturality, Category.assoc _ (L.map f), Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, k, Category.assoc]

end OAI.NumberTheory.Langlands.Fock
