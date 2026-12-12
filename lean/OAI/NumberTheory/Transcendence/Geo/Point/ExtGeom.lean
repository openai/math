module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Geometric points over fields

If `X` locally finite type over field `k`, then points over
any alg closed extension `K` surject onto closed points, so are
dense. If `X` reduced, morphisms to separated targets are determined
by their action on geometric points.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} {k K : Type u} [Field k] [Field K]

namespace Scheme.Hom

/-- Dense families of points determine morphisms from reduced sources. -/
lemma ext_geom_dense [IsReduced X] {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (w : f ≫ s = g ≫ s)
    {I : Type*} (p : I → X.pt K) (hd : DenseRange fun i => (p i).support)
    (h : ∀ i, f.pt (p i) = g.pt (p i)) : f = g := by
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated s w _ (equalizer.condition f g)
  constructor
  refine Dense.mono ?_ hd
  rintro _ ⟨i, rfl⟩
  refine ⟨equalizer.lift (p i).hom (congrArg Scheme.pt.hom (h i))
    (IsLocalRing.closedPoint K), ?_⟩
  erw [← comp_apply, equalizer.lift_ι]
  rfl

variable [IsAlgClosed K]

set_option maxHeartbeats 800000 in
lemma exists_geom_of_locallyClosed (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (i : (Sp k).pt K) {U : Set X} (hne : U.Nonempty) (hc : IsLocallyClosed U) :
    ∃ p : π.fiberPt i, p.val.support ∈ U := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd π i.hom)
  have h : ((pullback.fst π i.hom) ⁻¹' U).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have : x ∈ Set.range (pullback.fst π i.hom) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim ..⟩
    obtain ⟨y,rfl⟩ := this
    exact ⟨y,hx⟩
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints h (hc.preimage (continuous _))
  refine ⟨⟨⟨pointOfClosedPoint (pullback.snd π i.hom) y hy' ≫ pullback.fst ..⟩,
    Scheme.pt.ext ?_⟩, ?_⟩
  · change (_ ≫ _) ≫ _ = _
    erw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · change (_ ≫ _ : Sp K ⟶ X) (IsLocalRing.closedPoint K) ∈ U
    erw [comp_apply, pointOfClosedPoint_apply]
    exact hy

lemma exists_geom_of_closed (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (i : (Sp k).pt K) {x : X} (hx : IsClosed {x}) :
    ∃ p : π.fiberPt i, p.val.support = x :=
  π.exists_geom_of_locallyClosed i (Set.singleton_nonempty x) hx.isLocallyClosed

lemma denseRange_geom (π : X ⟶ Sp k) [LocallyOfFiniteType π] (i : (Sp k).pt K) :
    DenseRange fun p : π.fiberPt i => p.val.support := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨p,hp⟩ := π.exists_geom_of_locallyClosed i hne hU.isLocallyClosed
  exact ⟨_,hp,p,rfl⟩

lemma ext_geom [IsReduced X] {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (w : f ≫ s = g ≫ s)
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] (i : (Sp k).pt K)
    (h : ∀ p : π.fiberPt i, f.pt p.val = g.pt p.val) : f = g :=
  ext_geom_dense s w _ (π.denseRange_geom i) h

end Scheme.Hom

namespace SFT

variable {S T : SchFT k}

lemma Hom.ext_geom_dense [IsReduced S.X] {f g : S ⟶ T} {i : (Sp k).pt K}
    {I : Type*} (p : I → S.pt i) (hd : DenseRange fun t => (p t).val.support)
    (h : ∀ t, f.pt (p t) = g.pt (p t)) : f = g :=
  Hom.ext (Scheme.Hom.ext_geom_dense T.π (f.over.trans g.over.symm) _ hd
    fun t => congrArg Subtype.val (h t))

variable [IsAlgClosed K]

lemma denseRange_geom (S : SchFT k) (i : (Sp k).pt K) :
    DenseRange fun p : S.pt i => p.val.support :=
  S.π.denseRange_geom i

lemma Hom.ext_geom [IsReduced S.X] {f g : S ⟶ T} (i : (Sp k).pt K)
    (h : ∀ p : S.pt i, f.pt p = g.pt p) : f = g :=
  Hom.ext_geom_dense id (S.denseRange_geom i) h

end SFT

end AlgebraicGeometry
