module

public import OAI.NumberTheory.Vojta.Comparison.Variety
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties
import OAI.NumberTheory.Vojta.KrullDimension

/-! # Resolution and general type -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (logMeaning)

variable {X Y : Scheme.{0}}

attribute [local instance] IsProjective.isProper

lemma projective_iff (f : Y ⟶ X) :
    OAI.NumberTheory.Vojta.Projective f ↔ IsProjective f := by
  unfold OAI.NumberTheory.Vojta.Projective
  have hr : IsProjective f ↔ ∃ (ι : Type) (_ : Finite ι) (g : Y ⟶ PSpace ι),
      IsClosedImmersion (Limits.prod.lift f g) :=
    ⟨fun h => h.embedding, fun h => ⟨h⟩⟩
  rw [hr]
  exact exists_congr fun ι => by rw [PSpace.eq_proj]

lemma positiveDimensional_iff (i : Y ⟶ X) :
    IsPositiveDimensionalSubvariety i ↔ IsIntegral Y ∧ IsClosedImmersion i ∧ Nontrivial Y := by
  unfold IsPositiveDimensionalSubvariety
  exact and_congr_right fun _ => and_congr_right fun _ => (OAI.NumberTheory.Vojta.nontrivial_iff_topologicalKrullDim_pos Y).symm

variable {k : Type} [Field k] [CharZero k]
variable {π : X ⟶ sp k} {D : Set X} {f : Y ⟶ X}

lemma resolution_iff (h : IsClosed D) :
    Resolution π D f ↔ Geometry.Resolves π D f := by
  constructor
  · rintro ⟨_, _, hp, hb, hd⟩
    have hproj := (projective_iff _).mp hp
    exact ⟨‹_›, hproj, hb,
      ((logMeaning (f ≫ π)).snc _).mpr ⟨‹_›, h.preimage f.continuous, hd⟩⟩
  · rintro ⟨hi, hp, hb, hd⟩
    obtain ⟨hs, _, hd⟩ := ((logMeaning (f ≫ π)).snc _).mp hd
    exact ⟨hi, hs, (projective_iff _).mpr hp, hb, hd⟩

lemma represents_logCanonical (hf : Geometry.Resolves π D f) :
    Represents (Geometry.logCanonical (f ≫ π) (f ⁻¹' D)) (logK π D f) := by
  have := hf.integral
  have := hf.projective
  have H := logMeaning (f ≫ π)
  obtain ⟨hs, _, _⟩ := (H.snc _).mp hf.snc
  have nc := H.subset _ hf.snc
  have r := represents_logCanonicalBundle (f ≫ π) (D := Geometry.boundaryIdeal (f ⁻¹' D)) ((H.nc _).mp nc).2
  rw [(H.divisor _ nc).1] at r
  exact r

lemma res_big_iff (hf : Geometry.Resolves π D f) :
    Big (f ≫ π) (logK π D f) ↔ Geometry.Big (Geometry.logCanonical (f ≫ π) (f ⁻¹' D)) := by
  have := hf.integral
  have := hf.projective
  exact (represents_logCanonical hf).big_iff _

lemma generalType_iff (π : X ⟶ sp k) (h : IsClosed D) :
    GeneralType π D ↔ Geometry.LogGeneral π D :=
  exists_congr fun _ => exists_congr fun _ => by
    rw [resolution_iff h]
    exact and_congr_right res_big_iff

lemma logGeneralTypePair_iff (π : X ⟶ sp k) (h : IsClosed D) :
    Pair π D ↔ Geometry.GeomLogGeneral π D :=
  generalType_iff _ (h.preimage (proj π).continuous)

lemma exceptionalUnion_eq (π : X ⟶ sp k) (h : IsClosed D) :
    exceptionalUnion π D = Geometry.badUnion π D := by
  refine congrArg (D ∪ ·) (Set.ext fun x => ?_)
  simp only [Set.mem_ofPred_eq, positiveDimensional_iff]
  constructor
  · rintro ⟨Y, i, ⟨a, b, c⟩, ne, ng, hx⟩
    exact ⟨Y, a, c, i, b, ne,
      (generalType_iff _ (h.preimage i.continuous)).not.mp ng, hx⟩
  · rintro ⟨Y, a, c, i, b, ne, ng, hx⟩
    exact ⟨Y, i, ⟨a, b, c⟩, ne,
      (generalType_iff _ (h.preimage i.continuous)).not.mpr ng, hx⟩

lemma exceptionalLocus_eq (π : X ⟶ sp k) (h : IsClosed D) :
    E π D = Geometry.exceptional π D :=
  congrArg ((proj π) '' ·) (exceptionalUnion_eq _ (h.preimage (proj π).continuous))

end OAI.NumberTheory.Vojta.Comparison
