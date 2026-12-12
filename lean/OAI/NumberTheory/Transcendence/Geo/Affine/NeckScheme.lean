module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Neck
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubClosed
import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
import OAI.NumberTheory.Transcendence.Geo.Affine.Graph
import OAI.NumberTheory.Transcendence.Geo.Point.ClosedRep

/-! # Neck excision in analytic fibers
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology SFT

variable (R : Type) [Ring R]

private lemma factor_neck
    {D X W : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace W]
    (d : C(D, X)) (a : C(D, W)) (i : C(W, X)) (eq : i.comp a = d)
    (s b : Set X) (hi : IsEmbedding i) (hs : range i = s)
    (h : ∀ n, Function.Bijective (subPull R a (mapsTo_preimage a (i ⁻¹' b)) n)) :
    NeckExcision R s b d := by
  subst d
  refine ⟨fun x => hs ▸ mem_range_self (a x), fun n => ?_⟩
  have ht := subPull_bijective_homeomorph R _ (isHomeomorph_subRep i s hi hs)
    (subVal s ⁻¹' b) n
  have gg := subPull_comp R a (mapsTo_preimage a (i ⁻¹' b)) (subRep i s hs)
    (show MapsTo (subRep i s hs) (i ⁻¹' b) (subVal s ⁻¹' b) from fun _ hx => hx) n
  exact (congrArg (fun f => Function.Bijective (DFunLike.coe f)) gg).mp ((h n).comp ht)

variable [BettiExcision] {S : Scheme.{0}} (z : S.pt ℂ) {D X : SFT S}

lemma neckExcision_anSet (d : D ⟶ X) [IsClosedImmersion d.hom]
    {B Y : Set X.X} (hb : IsClosed B) (hy : Y = range d.hom ∪ B) :
    NeckExcision R (X.anSet z Y) (X.anSet z B) (d.an z) := by
  obtain ⟨Z,k,ck,rfl⟩ := exists_closedRep hb
  -- scheme version of the union
  obtain ⟨W,a,b,i,ci,rfl,rfl,cover⟩ := exists_union d k
  have ca : IsClosedImmersion a.hom := isClosedImmersion_of_comp a i ‹_›
  have cb : IsClosedImmersion b.hom := isClosedImmersion_of_comp b i ck
  have cov : range a.hom ∪ range b.hom = univ := eq_univ_of_forall cover
  have ri : range i.hom = Y := by
    rw [hy]
    change range i.hom = range (i.hom ∘ a.hom) ∪ range (i.hom ∘ b.hom)
    rw [range_comp, range_comp, ← image_union, cov, image_univ]
  have rb : range b.hom = i.hom ⁻¹' range (b ≫ i).hom := by
    change range b.hom = i.hom ⁻¹' range (i.hom ∘ b.hom)
    rw [range_comp, preimage_image_eq _ i.hom.isClosedEmbedding.injective]
  -- neck square is proper closed excision
  apply factor_neck R _ _ _ (comp_an a i z).symm _ _
    (i.isEmbedding_an z) (i.range_an_eq z ri)
  have exc : IsProperExcision b.hom a.hom :=
    .of_closed_cover _ _ (fun w => (cover w).symm)
  rw [Hom.preimage_anSet]
  exact subPull_bijective_excision R z b a (Or.inl exc) _ rb

end OAI.NumberTheory.Transcendence.Betti
