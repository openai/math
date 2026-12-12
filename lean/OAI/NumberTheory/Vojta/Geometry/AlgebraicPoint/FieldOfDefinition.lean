module

public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Algebraic points in the headline statements

We use actual scheme-theoretic points with values in an algebraic
closure (or other extension), and the actual intermediate field of
definition, the image of the residue field.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

/-- Extension-valued points by the functor of points. "Alg" is mnemonic
for intended use (algebraic extensions), not a restriction. -/
def AlgPoint {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (Ω : Type) [Field Ω] [Algebra K Ω] :=
  {x : X.pt Ω // x.hom ≫ π = Sp.map (algebraMap K Ω)}

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

abbrev support : X := x.val.support

lemma liesOver : π.pt x.val = Sp.pt (algebraMap K Ω) :=
  Scheme.pt.ext x.property

/-- Field of definition K(x). -/
def field : IntermediateField K Ω where
  carrier := x.val.evalField
  mul_mem' := mul_mem
  add_mem' := add_mem
  inv_mem' := fun _ => inv_mem
  algebraMap_mem' r := by
    apply Scheme.pt.evalField_pt_le π x.val
    rw [x.liesOver, Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
    exact Subfield.subset_closure ⟨r, rfl⟩

lemma defined_iff (E : IntermediateField K Ω) :
    (∃ y : X.pt E, y.map E.val.toRingHom = x.val) ↔ x.field ≤ E := by
  have he : Set.range E.val.toRingHom = E := Subtype.range_coe
  rw [Scheme.pt.exists_map_field_iff, he, ← x.val.coe_evalField]
  rfl

def fromResidue : X.residueField x.support →+* x.field :=
  x.val.evalRes.codRestrict x.field (fun r => ⟨r, rfl⟩)

lemma fromResidue_surjective : Function.Surjective x.fromResidue := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

/-- The point over its field of definition. -/
def desc : X.pt x.field := (X.ptRes x.support).map x.fromResidue

lemma map_desc : x.desc.map x.field.val.toRingHom = x.val := by
  rw [desc, Scheme.pt.map_map]
  exact x.val.ptRes_map_evalRes

lemma support_desc : x.desc.support = x.support := by
  rw [← x.desc.support_map x.field.val.toRingHom, x.map_desc]

lemma desc_over : x.desc.hom ≫ π = Sp.map (algebraMap K x.field) := by
  have : π.pt x.desc = Sp.pt (algebraMap K x.field) := by
    apply Scheme.pt.map_field_injective x.field.val.toRingHom
    dsimp only
    rw [← Scheme.pt.pt_map, x.map_desc, x.liesOver, Sp.pt_map]
    rfl
  exact congrArg Scheme.pt.hom this

instance : IsPreimmersion x.desc.hom := by
  have : IsClosedImmersion (Sp.map x.fromResidue) :=
    IsClosedImmersion.spec_of_surjective _ x.fromResidue_surjective
  rw [desc, Scheme.pt.hom_map]
  infer_instance

variable [Algebra.IsAlgebraic K Ω] [IsSeparated π] [LocallyOfFiniteType π]

instance : Module.Finite K x.field := by
  have hi : IsIntegralHom (x.desc.hom ≫ π) := by
    rw [x.desc_over]
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hi' := IsIntegralHom.of_comp x.desc.hom π
  have hcl : IsClosedImmersion x.desc.hom :=
    .of_isPreimmersion _ x.desc.hom.isClosedMap.isClosed_range
  have h : IsFinite (x.desc.hom ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [x.desc_over] at h
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp h)

instance [NumberField K] : NumberField x.field :=
  NumberField.of_module_finite K _

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
