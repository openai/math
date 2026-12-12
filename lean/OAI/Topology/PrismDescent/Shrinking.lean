import OAI.CategoryTheory.DG.NerveDeformation
import OAI.Topology.PrismDescent.Deformations

/-!
For a pointwise injection of plot systems, deformation into the image gives a
weak equivalence on the nerves of their categories of elements.
-/

namespace OAI

noncomputable section

open _root_.CategoryTheory Functor Category Limits Opposite

set_option backward.isDefEq.respectTransparency false

namespace Topology.PrismDescent
open OAI.CategoryTheory.DG

variable {X Y : Plots} (f : X ⟶ Y)

def inImage : ObjectProperty Y.Elements :=
  fun x => InImage f x.1.unop x.2

def toInImage : X.Elements ⥤ (inImage f).FullSubcategory :=
  (inImage f).lift f.mapElements (fun x => ⟨x.2, rfl⟩)

private theorem toInImage_equivalence (inj : ∀ P : Prism, Function.Injective (f.app (op P))) :
    (toInImage f).IsEquivalence := by
  let u := toInImage f
  have : u.Full := by
    constructor
    intro x y g
    let a := (inImage f).ι.map g
    have h : X.map a.hom x.2 = y.2 := inj y.1.unop
      ((f.naturality_apply a.hom x.2).trans a.map_val)
    exact ⟨⟨a.hom, h⟩, rfl⟩
  have : u.Faithful :=
    ⟨fun {x y _ _} h => CategoryTheory.Functor.Elements.Hom.ext (congrArg (fun g => ((inImage f).ι.map g).hom) h)⟩
  have : u.EssSurj := by
    constructor
    rintro ⟨@⟨P, y⟩, h⟩
    obtain ⟨x, hx⟩ := h
    change f.app P x = y at hx
    exact ⟨X.elementsMk P x, ⟨eqToIso (ObjectProperty.FullSubcategory.ext
      (congrArg (Y.elementsMk P) hx))⟩⟩
  exact {}

/-- Reduction of a deformation to a full subcategory. -/
theorem resolves_inImage (inj : ∀ P : Prism, Function.Injective (f.app (op P)))
    (w : WeakEq (nerveMap (inImage f).ι)) : Resolves f := by
  have := toInImage_equivalence f inj
  exact (resolves_iff f).mpr ((weakEq_nerveMap_equivalence (toInImage f)).comp w)

theorem shrinking_resolves (inj : ∀ P : Prism, Function.Injective (f.app (op P)))
    (h : ShrinksIntoImage f) : Resolves f := by
  apply resolves_inImage f inj
  apply NerveInclusion.weakEq_of_deform
  intro I _ _ u
  let p := u ⋙ Functor.Elements.π Y
  obtain ⟨d⟩ := h I (fun i => (p.obj i).unop) (fun i => (u.obj i).2)

  let prod : Prismᵒᵖ ⥤ Prismᵒᵖ := {
    obj := fun P => op (P.unop.prod d.T)
    map := fun a => (Prism.prodMap a.unop (𝟙 d.T)).op
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  have away {i j} (a : i ⟶ j) :
      Y.map ((p ⋙ prod).map a) (d.deform i) = d.deform j :=
    d.natural j i (p.map a).unop (u.map a).map_val
  let atEnd : p ⋙ prod ⟶ p := {
    app := fun _ => (Prism.onLeft _ d.t).op
    naturality := fun _ _ _ => rfl
  }
  let m : I ⥤ Y.Elements := {
    obj := fun i => Y.elementsMk ((p ⋙ prod).obj i) (d.deform i)
    map := fun a => ⟨(p ⋙ prod).map a, away a⟩
    map_id := fun _ => CategoryTheory.Functor.Elements.Hom.ext ((p ⋙ prod).map_id _)
    map_comp := fun _ _ => CategoryTheory.Functor.Elements.Hom.ext ((p ⋙ prod).map_comp _ _)
  }
  let v : I ⥤ Y.Elements := {
    obj := fun i => Y.elementsMk (p.obj i) (Y.map (atEnd.app i) (d.deform i))
    map := fun {i j} a => ⟨p.map a, by
      change Y.map (p.map a) (Y.map (atEnd.app i) (d.deform i)) = _
      rw [← Y.map_comp_apply, ← atEnd.naturality, Y.map_comp_apply, away]
    ⟩
    map_id := fun _ => CategoryTheory.Functor.Elements.Hom.ext (p.map_id _)
    map_comp := fun _ _ => CategoryTheory.Functor.Elements.Hom.ext (p.map_comp _ _)
  }
  refine ⟨m, v, ⟨?_⟩, ⟨?_⟩, d.keep, d.finish⟩
  · exact {
      app := fun i => ⟨(Prism.onLeft _ d.s).op, d.start i⟩
      naturality := fun _ _ _ => rfl
    }
  · exact {
      app := fun i => ⟨atEnd.app i, rfl⟩
      naturality := fun _ _ _ => rfl
    }

end Topology.PrismDescent

end

end OAI
