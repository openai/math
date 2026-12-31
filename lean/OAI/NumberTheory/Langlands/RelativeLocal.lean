module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.PerfectionPullback

/-! # Relative criterion for perfect locality -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y Z : Space k}

set_option backward.isDefEq.respectTransparency.types false in
lemma PerfectLocal.relative [PerfectLocal p Y] (f : X ⟶ Y)
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (a : Spec A ⟶ Y),
      PerfectLocal p (pb f a)) :
    PerfectLocal p X := by
  refine ⟨⟨?_,?_⟩⟩
  · intro A x x' e
    rw [coreProj_app,coreProj_app] at e
    apply ZLocal.bind (PerfectLocal.back_eq p (x := f.app x) (y := f.app x')
      (by rw [← Hom.naturality,e,Hom.naturality]))
    intro B φ ef
    let b := Y.map (core.map p φ) (f.app x)
    let a := ofPoint b
    have := h _ a
    let z : pb f a (core p B) :=
      ⟨(X.map (core.map p φ) x,𝟙 _),by rw [Hom.naturality]; exact (Y.map_id _).symm⟩
    let z' : pb f a (core p B) :=
      ⟨(X.map (core.map p φ) x',𝟙 _),by rw [Hom.naturality,← ef]; exact (Y.map_id _).symm⟩
    have he : (pb f a).map (core.proj p B) z = (pb f a).map (core.proj p B) z' := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      change X.map _ (X.map _ _) = X.map _ (X.map _ _)
      simpa only [← map_comp,core.map_proj] using congrArg (X.map φ) e
    refine (PerfectLocal.back_eq p he).mono fun ψ j => ?_
    rw [map_comp,map_comp]
    exact congrArg (pb.fst ..).app j
  · intro A x
    apply ZLocal.bind ((PerfectLocal.zarEquiv (p := p)).surj (f.app x))
    rintro B φ ⟨y,e⟩
    let a := ofPoint (X := Y) y
    have := h _ a
    let z : pb f a B :=
      ⟨(X.map φ x, core.proj p B),by rw [Hom.naturality]; exact e.symm⟩
    apply ((PerfectLocal.zarEquiv (p := p)).surj z).mono
    rintro C ψ ⟨u,g⟩
    rw [map_comp]
    exact ⟨u.val.1, congrArg (pb.fst ..).app g⟩

lemma PerfectLocal.of_iso (e : X ≅ Y) [PerfectLocal p X] :
    PerfectLocal p Y :=
  (ZarEquiv.of_iso e.hom).perfectLocal p

/-- Base change of a perfected morphism along a perfect space. -/
lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.perfection_slice
    {T : Space k} [IsPerfect p Z] {a : T ⟶ X} {b : T ⟶ Z} {f : X ⟶ Y}
    {g : Z ⟶ Y.perfection p} (s : IsPullback a b f (g ≫ perfection.proj p Y)) :
    IsPullback (a.perfection p) (perfection.proj p T ≫ b) (f.perfection p) g := by
  rw [← Hom.perfection_proj]
  rw [← Category.comp_id (f.perfection p)]
  refine (s.perfection p).paste_vert (.of_vert_isIso ⟨?_⟩)
  apply perfection.hom_ext
  rw [Category.comp_id,Hom.perfection_proj,Category.assoc]

lemma perfectLocal_perfection [PerfectLocal p (Y.perfection p)] {f : X ⟶ Y}
    (hf : Representable f) :
    PerfectLocal p (X.perfection p) := by
  refine .relative p (f.perfection p) ?_
  intro A h a
  have s := pb.isPullback f (a ≫ perfection.proj p Y)
  have := hf s
  exact .of_iso p ((s.perfection_slice p).isoIsPullback _ _ (pb.isPullback ..))

end OAI.NumberTheory.Langlands.AG
