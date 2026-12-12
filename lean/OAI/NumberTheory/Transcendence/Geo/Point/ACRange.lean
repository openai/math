module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Range on geometric points -/

public section
open CategoryTheory Limits

namespace AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

namespace Scheme.Hom
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma ac_mem_range (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y.pt K) :
    y ∈ Set.range f.pt ↔ y.support ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.support, rfl⟩
  intro hy
  have e : IsLocalRing.closedPoint K ∈ Set.range (pullback.fst y.hom f) := by
    rw [Scheme.Pullback.range_fst]
    exact hy
  have := LocallyOfFiniteType.jacobsonSpace (pullback.fst y.hom f)
  obtain ⟨x,-⟩ := e
  obtain ⟨z,-,hz⟩ := nonempty_inter_closedPoints ⟨x,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  refine ⟨⟨pointOfClosedPoint (pullback.fst y.hom f) z hz ≫ pullback.snd _ _⟩, ?_⟩
  apply Scheme.pt.ext
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      pointOfClosedPoint_comp, Category.id_comp]

lemma ac_surjective (f : X ⟶ Y) [LocallyOfFiniteType f] [Surjective f] :
    Function.Surjective (f.pt : X.pt K → _) :=
  fun y ↦ (f.ac_mem_range y).mpr (f.surjective _)

end Scheme.Hom

namespace SFT.Hom
variable {S : Scheme.{u}} {X Y : SFT S} {s : S.pt K}

lemma ac_mem_range (f : X ⟶ Y) (y : Y.pt s) :
    y ∈ Set.range f.pt ↔ y.val.support ∈ Set.range f.hom := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.support, rfl⟩
  intro h
  obtain ⟨x,e⟩ := (f.hom.ac_mem_range y.val).mpr h
  exact ⟨⟨x, by rw [← f.pt_over, e]; exact y.prop⟩, Subtype.ext e⟩

lemma ac_surjective (f : X ⟶ Y) [Surjective f.hom] :
    Function.Surjective (f.pt : X.pt s → _) :=
  fun y ↦ (f.ac_mem_range y).mpr (f.hom.surjective _)

end SFT.Hom
end AlgebraicGeometry
