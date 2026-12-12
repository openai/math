module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep

/-! # Subset version of closed excision
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology AlgebraicGeometry.SFT

variable (R : Type) [Ring R]

section
variable {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace D] [TopologicalSpace E] {s : Set X} {t : Set Y}

/-- Compare subset and pair versions. -/
lemma subPull_bijective_iff
    (d : C(D, X)) (e : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hd : IsEmbedding d) (rd : range d = s) (he : IsEmbedding e) (re : range e = t)
    (w : f.comp d = e.comp g) (h : MapsTo f s t) (i : ℤ) :
    Function.Bijective (subPull R f h i) ↔
      Function.Bijective (relPullH R d e f g w i) := by
  have comm : (subEquiv R d s hd rd i) ∘ (subPull R f h i) =
      (relPullH R d e f g w i) ∘ (subEquiv R e t he re i) :=
    funext (subEquiv_subPull R _ _ _ _ _ _ _ _ _ _ _ _)
  rw [← Function.Bijective.of_comp_iff' (LinearEquiv.bijective (subEquiv R d s hd rd i)),
    comm, Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)]

lemma subPull_bijective_homeomorph (f : C(X, Y)) (hf : IsHomeomorph f) (t : Set Y) (i : ℤ) :
    Function.Bijective (subPull R f (mapsTo_preimage f t) i) := by
  refine subPull_bijective R _ _ (pullH_bijective R f hf) (pullH_bijective R _ ?_) i
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩
  · exact (IsEmbedding.of_comp_iff .subtypeVal).mp (hf.isEmbedding.comp .subtypeVal)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hf.surjective y
    exact ⟨⟨x,hy⟩,rfl⟩

end

variable [BettiExcision] {S : Scheme.{0}} (z : S.pt ℂ) {Z X Y : SFT S}

lemma subPull_bijective_excision (i : Z ⟶ X) [IsClosedImmersion i.hom] (f : Y ⟶ X)
    (h : IsExcision i.hom f.hom) (B : Set X.X) (hi : range i.hom = B) (n : ℤ) :
    Function.Bijective (subPull R (f.an z) (mapsTo_preimage _ (X.anSet z B)) n) := by
  let j := Limits.pullback.snd i f
  let g := Limits.pullback.fst i f
  have sq : IsPullback g j i f := IsPullback.of_hasPullback _ _
  have cj : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_hom sq) ‹_›
  have rj : range (j.an z) = f.an z ⁻¹' X.anSet z B :=
    j.range_an_eq z (by rw [range_hom_of_isPullback sq.flip, hi] :
      range j.hom = f.hom ⁻¹' B)
  exact (subPull_bijective_iff R _ _ _ _ (j.isEmbedding_an z) rj
    (i.isEmbedding_an z) (i.range_an_eq z hi) (an_comm z sq.w.symm) _ _).mpr
    ((BettiExcision.excision z R i f g j h (isPullback_hom sq)).qiso n)

end OAI.NumberTheory.Transcendence.Betti
