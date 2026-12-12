module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorPair
import OAI.NumberTheory.Transcendence.Geo.Affine.Graph
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Excision and product pair boundaries

Closed union of two pieces gives proper excision; existence of product
boundary union and proper excision for the boundary square. Used to
identify relative Künneth maps, e.g., for Nori.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.IsProperExcision.of_closed_cover {X Y Z : Scheme.{0}}
    (i : Z ⟶ X) (f : Y ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion f]
    (h : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range f) :
    IsProperExcision i f where
  closed := inferInstance
  proper := inferInstance
  lifts := by
    intro K _ x hx
    obtain ⟨y,hy⟩ : x ∈ Set.range f.pt := by
      rw [Scheme.Hom.range_pt_support] at hx ⊢
      exact (h x.support).resolve_left hx
    exact ⟨y, hy, fun _ e => f.pt_injective (e.trans hy.symm)⟩

variable {S : Scheme.{0}} {X Y Z W : SFT S} {f : Y ⟶ X} {g : W ⟶ Z}

namespace AlgebraicGeometry.SFT

lemma isPullback_prodMap_cross (f : Y ⟶ X) (g : W ⟶ Z) :
    IsPullback (prodMap f (𝟙 W)).hom (prodMap (𝟙 Y) g).hom
      (prodMap (𝟙 X) g).hom (prodMap f (𝟙 Z)).hom := by
  refine .of_right ?_ ?_ (isPullback_id_prodMap X g).flip
  · simpa using (isPullback_id_prodMap Y g).flip
  · simp [← comp_hom, ← prodMap_comp]

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell.PairBoundary

attribute [local implicit_reducible] SFT.prodFunctor

variable (b : PairBoundary (SFT.prodFunctor S) f g)

structure IsUnion : Prop where
  closed : IsClosedImmersion b.toI.hom
  cover : ∀ x, x ∈ Set.range b.left.hom ∨ x ∈ Set.range b.right.hom

theorem exists_isUnion (f : Y ⟶ X) (g : W ⟶ Z)
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] :
    ∃ b : PairBoundary (SFT.prodFunctor S) f g, b.IsUnion := by
  obtain ⟨U,l,r,i,cl,hl,hr,h⟩ := SFT.exists_union (SFT.prodMap f (𝟙 Z)) (SFT.prodMap (𝟙 X) g)
  refine ⟨⟨U,i,l,r,hl,hr,?_⟩,cl,h⟩
  have : Mono i := (SFT.forget S).mono_of_mono_map (inferInstanceAs (Mono i.hom))
  rw [← cancel_mono i, Category.assoc, Category.assoc, hl, hr]
  exact sq_comm ..

lemma pullback :
    IsPullback (SFT.prodMap f (𝟙 W)).hom (SFT.prodMap (𝟙 Y) g).hom b.right.hom b.left.hom := by
  have h : IsPullback (SFT.prodMap f (𝟙 W)).hom (SFT.prodMap (𝟙 Y) g).hom
      (b.right.hom ≫ b.toI.hom) (b.left.hom ≫ b.toI.hom) := by
    rw [← SFT.comp_hom, ← SFT.comp_hom, b.right_fac, b.left_fac]
    exact SFT.isPullback_prodMap_cross f g
  refine .mk' (congrArg SFT.Hom.hom b.sq) (fun _ _ _ => h.hom_ext) ?_
  intro T a c w
  have e : a ≫ b.right.hom ≫ b.toI.hom = c ≫ b.left.hom ≫ b.toI.hom := by
    rw [← Category.assoc, ← Category.assoc, w]
  exact ⟨h.lift a c e, h.lift_fst .., h.lift_snd ..⟩

instance [IsClosedImmersion f.hom] : IsClosedImmersion b.left.hom :=
  SFT.isClosedImmersion_of_comp _ b.toI <| by
    rw [b.left_fac]
    exact SFT.isClosedImmersion_prodMap ..

instance [IsClosedImmersion g.hom] : IsClosedImmersion b.right.hom :=
  SFT.isClosedImmersion_of_comp _ b.toI <| by
    rw [b.right_fac]
    exact SFT.isClosedImmersion_prodMap ..

theorem IsUnion.properExcision [IsClosedImmersion f.hom] [IsClosedImmersion g.hom]
    {b : PairBoundary (SFT.prodFunctor S) f g} (h : b.IsUnion) :
    IsProperExcision b.right.hom b.left.hom :=
  .of_closed_cover _ _ (fun x => (h.cover x).symm)

end OAI.NumberTheory.Transcendence.Cell.PairBoundary
