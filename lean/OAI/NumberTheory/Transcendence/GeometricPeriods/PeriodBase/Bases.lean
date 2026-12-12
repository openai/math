module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.GeometricSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Curves.Patching
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Bases of the voyage

Closure of Tin and Air (principal refinements, generic density).
Via MarkedSystems.Desk; for Nullstellensatz as in Curves.Patching,
cf. PeriodSystems. Genericity here
is elementary in affine coordinates; adapts Aureate.Regular, cf. also
Museum.Base.Geometry (in greater generality).
-/

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open PeriodBounds.MarkedSystems
open scoped TensorProduct

namespace Tin

variable (H : Hall)

private theorem separate {a b : H.A} (e : ∀ s, H.eval s a = H.eval s b) : a = b :=
  Sol.eq_of_forall (algebraMap H.E ℂ) fun x => by
    obtain ⟨s, rfl⟩ := H.surjective x
    exact e s

private theorem span (S : Set H.A) (h : ∀ s, ∃ r ∈ S, H.eval s r ≠ 0) :
    Ideal.span S = ⊤ := by
  by_contra hn
  obtain ⟨m, _, hs⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal (algebraMap H.E ℂ) m
  obtain ⟨s, rfl⟩ := H.surjective x
  obtain ⟨r, hr, nr⟩ := h s
  exact nr (hs (Ideal.subset_span hr))

open Algebra.TensorProduct

private theorem principal (r : H.A) (hr : r ≠ 0) :
    ∃ (J : Hall) (f : Hom J H), f.Inlet r := by
  have geom (F : Type) [Field F] [Algebra H.E F] : IsDomain (Localization.Away r ⊗[H.E] F) := by
    have := H.geometric F
    have inj : Function.Injective (algebraMap H.A (H.A ⊗[H.E] F)) :=
      includeLeft_injective (S := H.E) (algebraMap H.E F).injective
    have := PeriodBounds.ReturnBounds.domain_away ((map_ne_zero_iff _ inj).mpr hr)
    exact (cancelBaseChange H.E H.A H.A (Localization.Away r) F).symm.injective.isDomain _
  have : Algebra.Smooth H.E (Localization.Away r) := .comp _ H.A _
  have : IsDomain (Localization.Away r) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr))
  obtain ⟨m, _⟩ := Ideal.exists_maximal (Localization.Away r)
  obtain ⟨a, _⟩ := Sol.exists_over_maximal (algebraMap H.E ℂ) m
  let J : Hall := { E := H.E, A := Localization.Away r, geometric := geom, a := a }
  let f : Hom J H :=
    ⟨algebraMap H.A (Localization.Away r), le_refl _, fun x =>
      (IsScalarTower.algebraMap_apply H.E H.A (Localization.Away r) x).symm⟩
  refine ⟨J, f, rfl, ?_⟩
  change letI := (algebraMap H.A (Localization.Away r)).toAlgebra
         IsLocalization.Away r (Localization.Away r)
  rw [toAlgebra_algebraMap]
  infer_instance

end Tin

public theorem Tin.of_prerequisites : Tin where
  surj H := H.surjective
  lift f s t h := by
    obtain ⟨g, rfl, hg⟩ := f.through s t h
    exact ⟨g.lift, hg, g.loc_lift⟩
  inlet := Tin.principal
  see_ext H i := Tin.separate (turn H i)
  see_span H i := Tin.span (turn H i)

variable (H : Hall)

-- Countability as in the odd zeta formalization
public theorem hall_countable : Countable H.A := by
  obtain ⟨_, _, h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (Algebra.FiniteType.trans (R := ℚ) (S := H.E) (A := H.A) inferInstance inferInstance)
  exact (h.comp (MvPolynomial.basisMonomials _ _).repr.symm.surjective).countable

-- LC argument via a closed embedding from the period system regularity argument
-- (cf. also OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Topo.Sample, Geo.An.Actual).
open _root_.AlgebraicGeometry in
private theorem pt_baire : BaireSpace H.Pt := by
  have : LocallyOfFiniteType (Sp.map (algebraMap H.E H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨n, _, i, w, hi⟩ := exists_isClosedImmersion_affineSpace
    (Sp.map (algebraMap H.E H.A))
  have closed := ((AffineSpace.anHomeomorph n _).isClosedEmbedding.comp
    (i.isClosedEmbedding_an w)).comp (Sol.ptHomeo (algebraMap H.E ℂ) _).isClosedEmbedding
  have : LocallyCompactSpace H.Pt := closed.locallyCompactSpace
  infer_instance

public theorem mark_baire : BaireSpace H.Mark := by
  constructor
  intro f h d x
  obtain ⟨e, he, _⟩ := H.covering.isLocalHomeomorph x
  have := pt_baire H
  have : BaireSpace e.source :=
    (e.open_target.isOpenEmbedding_subtypeVal.comp
      e.toHomeomorphSourceTarget.isOpenEmbedding).baireSpace
  have hd : Dense (⋂ i, (Subtype.val : e.source → _) ⁻¹' f i) :=
    dense_iInter_of_isOpen (fun i => (h i).preimage continuous_subtype_val)
      (fun i => (d i).preimage e.open_source.isOpenEmbedding_subtypeVal.isOpenMap)
  rw [← Set.preimage_iInter] at hd
  exact closure_mono (Set.image_preimage_subset _ _)
    (mem_closure_image continuous_subtype_val.continuousAt (hd ⟨x, he⟩))

open Filter

private theorem residual_generic :
    ∀ᶠ s : H.Mark in residual H.Mark, Generic s := by
  have := hall_countable H
  have h : ∀ᶠ s in residual H.Mark, ∀ x : {x : H.A // x ≠ 0}, H.eval s x ≠ 0 := by
    refine eventually_countable_forall.mpr fun x => ?_
    change H.loc ⁻¹' {s | s x.val ≠ 0} ∈ _
    exact residual_of_dense_open
      ((isOpen_ne_fun (Sol.continuous_apply _) continuous_const).preimage H.loc.continuous)
      ((Sol.dense_nonvanishing _ x.property).preimage H.covering.isLocalHomeomorph.isOpenMap)
  filter_upwards [h] with s hs
  intro x y e
  change H.eval s x = H.eval s y at e
  by_contra w
  exact hs ⟨x - y, sub_ne_zero.mpr w⟩ (by simp [e])

public theorem Air.of_prerequisites : Air where
  dense H := by
    have := mark_baire H
    exact dense_of_mem_residual (residual_generic H)
  residual := residual_generic

end OAI.NumberTheory.Transcendence.GeometricPeriods
