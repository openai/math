module

public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType

/-!
# Independence of resolution

Comparing log canonical bundles (cf. [L] “Comparison on a resolved graph”,
and discussion of the definition of log general type).
For a proper birational morphism of smooth pairs with NC boundary and
reduced total-transform SNC upstairs, the log canonical upstairs differs from
the pullback of log canonical downstairs by an effective exceptional divisor.
Thus in the projective case log bigness is unchanged. Relate arbitrary resolutions
by a common resolution.

Also stability under base change by field extensions.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

lemma etaleAt_of_mem_isoLocus {f : Y ⟶ X} {y : Y} (h : f y ∈ isoLocus f) : f.EtaleAt y := by
  apply Scheme.Hom.EtaleAt.of_open (f := (f ⁻¹ᵁ isoLocus f).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact Scheme.Hom.etaleAt _ _

namespace CanonicalSpec

variable (canon : CanonicalSpec)
include canon

variable {π : X ⟶ Sp k} {D : Set X}

lemma discrepancy_effExceptional (f : Y ⟶ X)
    [Smooth π] [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : NC π D) (h' : SNC (f ≫ π) (f ⁻¹' D)) :
    EffExceptional f (logCanonical (f ≫ π) (f ⁻¹' D) / f.lineMap (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s, hs, hu⟩ := canon.discrepancy f h h' (constRdim _) (constRdim _)
  exact ⟨s, hs, fun y hy ↦ hu y (etaleAt_of_mem_isoLocus hy)⟩

attribute [local instance low] IsProjective.isProper

lemma qEff_resolves_iff {f : Y ⟶ X} [IsIntegral X] [Smooth π] [IsSeparated π]
    (h : NC π D) (hf : Resolves π D f) (n : ℕ) (H : X.Line) :
    QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H) ↔
      QEff (logCanonical π D ^ n / H) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := hf.integral
  have := hf.proper
  exact ((canon.discrepancy_effExceptional f h hf.snc).pow_div n H).qEff_iff
    (normal_of_smooth π) hf.birat

lemma big_resolves_iff {f : Y ⟶ X} [IsIntegral X] [Smooth π] [IsProjective π]
    (h : NC π D) (hf : Resolves π D f) :
    Big (logCanonical (f ≫ π) (f ⁻¹' D)) ↔ Big (logCanonical π D) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := hf.integral
  have := hf.proper
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  have := hH.compactSpace
  exact (canon.discrepancy_effExceptional f h hf.snc).big_iff (normal_of_smooth π)
    hf.birat hH.big

lemma logGeneral_iff [CharZero k] {f : Y ⟶ X} [IsSeparated π] (hf : Resolves π D f) :
    LogGeneral π D ↔ Big (logCanonical (f ≫ π) (f ⁻¹' D)) := by
  refine ⟨?_, fun h ↦ ⟨Y, f, hf, h⟩⟩
  rintro ⟨Y', f', hf', h⟩
  obtain ⟨Z, b, b', hb, hb', e⟩ := hf.common hf'
  have := hf.integral
  have := hf'.integral
  have := hf.projective
  have := hf'.projective
  have := hf.snc.smooth
  have := hf'.snc.smooth
  apply (canon.big_resolves_iff hf.snc.nc hb).mp
  change Big (logCanonical _ ((b ≫ f) ⁻¹' D))
  rw [← Category.assoc, e, Category.assoc]
  exact (canon.big_resolves_iff hf'.snc.nc hb').mpr h

omit canon in
lemma charZero [CharZero k] (i : Sp K ⟶ Sp k) : CharZero K := by
  obtain ⟨σ, -⟩ := Spec.map_surjective i
  let : Algebra k K := σ.hom.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap k K).injective

section

variable {i : Sp K ⟶ Sp k} {π' : Y ⟶ Sp K} {p : Y ⟶ X}
  [IsProjective π] [IsIntegral X]

lemma qEff_baseChange [Smooth π] (h : NC π D)
    (hb : IsPullback p π' π i) (n : ℕ) (H : X.Line) :
    QEff (logCanonical π' (p ⁻¹' D) ^ n / p.lineMap H) ↔
      QEff (logCanonical π D ^ n / H) := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective i
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [← qEff_baseChange_iff (σ := (σ.hom : k →+* K)) _ hb, map_div, map_pow]
  simp only [div_eq_mul_inv]
  exact (((canon.logCanonical_baseChange hb h (constRdim _)).pow n).mul (.refl _)).qEff_iff

lemma big_baseChange [IrreducibleSpace Y] [Smooth π] (h : NC π D)
    (hb : IsPullback p π' π i) :
    Big (logCanonical π' (p ⁻¹' D)) ↔ Big (logCanonical π D) := by
  obtain ⟨σ, rfl⟩ := Spec.map_surjective i
  exact (canon.logCanonical_baseChange hb h (constRdim _)).big_iff.trans
    (big_baseChange_iff (σ := (σ.hom : k →+* K)) _ hb)

end

variable [CharZero k] [IsProper π] [GeometricallyIntegral π]

lemma logGeneral_baseChange {i : Sp K ⟶ Sp k} {π' : Y ⟶ Sp K} {p : Y ⟶ X}
    (hD : IsClosed D) (hD' : D ≠ Set.univ) (hb : IsPullback p π' π i) :
    LogGeneral π' (p ⁻¹' D) ↔ LogGeneral π D := by
  have := charZero i
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨V, f, hf⟩ := exists_resolves π hD hD'
  have h := IsPullback.of_hasPullback f p
  have hf' := hf.baseChange hb h
  have : IsProper π' := MorphismProperty.of_isPullback hb inferInstance
  rw [canon.logGeneral_iff hf', canon.logGeneral_iff hf]
  have := hf.integral
  have := hf'.integral
  have := hf.projective
  have := hf.snc.smooth
  change Big (logCanonical _ ((pullback.snd f p ≫ p) ⁻¹' D)) ↔ _
  rw [← h.w]
  exact canon.big_baseChange hf.snc.nc (h.paste_vert hb)

lemma geom_iff (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    GeomLogGeneral π D ↔ LogGeneral π D :=
  canon.logGeneral_baseChange hD hD' (.of_hasPullback π (geomBase k))

end CanonicalSpec
end OAI.NumberTheory.Vojta.Geometry
