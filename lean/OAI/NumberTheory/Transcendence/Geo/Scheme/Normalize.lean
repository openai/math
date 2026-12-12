module

public import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization

/-!
# Normalizing in an extension field

Over a field of characteristic zero we show normalization of a scheme
locally of finite type in a finitely generated field is finite. It's
normal; hence, in dimension at most one, smooth.

Main results here:
* `Scheme.Hom.finite_fromNormalization`, `normal_normalization`,
  `smooth_fromNormalization_comp` and `essFiniteType_of_residue`.

Along the way:
* `IntermediateField.fg_of_essFiniteType` via effective descent
  (field recovered as a tensor equalizer) and Noetherianity.
* `RingHom.IsIntegral.finite_of_into_field` by Noether normalization.
* `strictMono_of_locallyQuasiFinite`, `dim_le_of_locallyQuasiFinite` and
  `smooth_of_dim_le_one` for normal schemes.
-/

@[expose] public section

open scoped TensorProduct

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Algebra.TensorProduct

/-- Intermediate fields of finitely generated extensions are finitely generated. -/
theorem fg_of_essFiniteType [Algebra.EssFiniteType k K] (E : IntermediateField k K) :
    E.FG := by
  let d := includeLeftSubRight k K
  have := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] K)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (isNoetherian_def.mp inferInstance (Ideal.span (d '' E)))
  choose x hx dx using fun i : s => hs i.property
  let F := adjoin k (Set.range x)
  refine fg_def.mpr ⟨_, Set.finite_range x, le_antisymm
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)) fun y hy => ?_⟩
  let g := mapOfCompatibleSMul F k K K K
  have hc (z) : d z ∈ RingHom.ker g ↔ z ∈ F := by
    simp only [RingHom.mem_ker, d, g, includeLeftSubRight_apply,
      map_sub, mapOfCompatibleSMul_tmul]
    rw [← includeLeftSubRight_apply, Algebra.IsEffective.of_faithfullyFlat F K z]
    change (∃ a : F, a.val = z) ↔ _
    simp
  have hk : Ideal.span (d '' E) ≤ RingHom.ker g := by
    rw [Ideal.span, he, Submodule.span_le]
    intro i hi
    change (⟨i, hi⟩ : s).val ∈ RingHom.ker g
    rw [← dx ⟨i, hi⟩, hc]
    exact subset_adjoin k _ (Set.mem_range_self _)
  exact (hc _).mp (hk (Ideal.subset_span ⟨_, hy, rfl⟩))

lemma finite_algebraicClosure (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] :
    Module.Finite k (algebraicClosure k K) := by
  have := essFiniteType_iff.mpr (fg_of_essFiniteType (algebraicClosure k K))
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end IntermediateField

open Function

namespace RingHom.IsIntegral
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

private theorem finite_aux
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra A B] [Algebra A K] [Algebra.IsIntegral A B] [Algebra.EssFiniteType A K]
    (hi : Injective (algebraMap A K)) (g : B →ₐ[A] K) (hg : Injective g) :
    Module.Finite A B := by
  let F := FractionRing A
  let := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower A F K := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  have := Algebra.EssFiniteType.of_comp A F K
  have := IntermediateField.finite_algebraicClosure F K
  let E := algebraicClosure F K
  have := IsIntegralClosure.finite A F E (integralClosure A E)
  let g' : B →ₐ[A] E := g.codRestrict (E.toSubalgebra.restrictScalars A) fun b =>
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := A) b).map g).tower_top.isAlgebraic)
  let g'' := g'.codRestrict (integralClosure A E) fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map g'
  exact .of_injective g''.toLinearMap fun _ _ h => hg (congrArg (fun b => b.val.val) h)

private theorem finite_normal
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {f : A →+* B} {g : B →+* K} (hf : f.IsIntegral) (hg : Injective g) (hi : Injective f)
    (he : (g.comp f).EssFiniteType) :
    f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have : Algebra.EssFiniteType A K := he
  exact finite_aux (hg.comp hi) ⟨g, fun _ => rfl⟩ hg

variable {k : Type*} [Field k] [CharZero k]

theorem finite_of_into_field {f : A →+* B} (hf : f.IsIntegral) {g : B →+* K}
    {u : k →+* A} (hu : u.FiniteType) (hg : Injective g)
    (he : (g.comp (f.comp u)).EssFiniteType) :
    f.Finite := by
  let Y := f.range
  let i := Y.subtype
  have hi : i.IsIntegral := tower_top (f := f.rangeRestrict) i hf
  let := (f.rangeRestrict.comp u).toAlgebra
  have := (g.comp i).domain_nontrivial
  have hf' : f.rangeRestrict.Finite := .of_surjective _ f.rangeRestrict_surjective
  have : Algebra.FiniteType k Y := hf'.to_finiteType.comp hu
  obtain ⟨s, a, ha, ha'⟩ := exists_integral_inj_algHom_of_fg k Y
  suffices i.Finite from this.comp hf'
  apply Finite.of_comp_finite (f := a.toRingHom)
  apply finite_normal (RingHom.IsIntegral.trans _ _ ha' hi) hg (Subtype.val_injective.comp ha)
  apply EssFiniteType.of_comp (algebraMap k _)
  rw [RingHom.comp_assoc, RingHom.comp_assoc,
    show a.toRingHom.comp (algebraMap k _) = algebraMap k Y from RingHom.ext a.commutes]
  exact he

end RingHom.IsIntegral

noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}

open Scheme

private lemma injective_app {p : Sp K ⟶ X} (hp : IntegralLLP p) (V : X.Opens) :
    Injective (p.app V).hom := by
  let := (p.app V).hom.toAlgebra
  have := hp.ic_app V
  exact IsIntegralClosure.algebraMap_injective _ Γ(X, V) _

private lemma opens_top (V : (Sp K).Opens) [Nontrivial Γ(Sp K, V)] : V = ⊤ := by
  rcases isEmpty_or_nonempty V with ⟨h⟩ | h
  · refine (not_subsingleton (Γ(Sp K, V)) ⟨fun a b =>
      TopCat.Presheaf.section_ext (Sp K).sheaf V a b (fun x hx => (h.false ⟨x, hx⟩).elim)⟩).elim
  obtain ⟨x⟩ := h
  exact top_unique fun y _ => Subsingleton.elim x.val y ▸ x.property

private lemma isField_sections (V : (Sp K).Opens) [Nontrivial Γ(Sp K, V)] :
    IsField Γ(Sp K, V) := by
  rw [opens_top V]
  exact isField_of_isIntegral_of_subsingleton _

private lemma normal_sections {p : Sp K ⟶ X} (hp : IntegralLLP p) (V : X.Opens)
    [Nonempty V] : IsDomain Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) := by
  let := (p.app V).hom.toAlgebra
  have hi := injective_app hp V
  have := hp.ic_app V
  have := hi.nontrivial
  let := (isField_sections (p ⁻¹ᵁ V)).toField
  have := (faithfulSMul_iff_algebraMap_injective Γ(X, V) _).mpr hi
  exact ⟨hi.isDomain _, IsIntegrallyClosed.of_isIntegrallyClosedIn _ Γ(Sp K, p ⁻¹ᵁ V)⟩

lemma normal_stalk_of_llp {p : Sp K ⟶ X} (hp : IntegralLLP p) (x : X) :
    IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x) := by
  obtain ⟨V,hV,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let y : V := ⟨x,hx⟩
  have : Nonempty V := ⟨y⟩
  obtain ⟨_,_⟩ := normal_sections hp V
  let : Algebra Γ(X,V) (X.Os x) := X.presheaf.algebra_section_stalk y
  let P := (hV.primeIdealOf y).asIdeal
  have : IsLocalization.AtPrime (X.Os x) P := hV.isLocalization_stalk y
  exact ⟨IsLocalization.isDomain_of_atPrime _ P,
    isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors⟩

private lemma ft_inv (k : Type u) [Field k] : (ΓSpecIso (.of k)).inv.hom.FiniteType :=
  RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (ΓSpecIso (.of k)).inv).2

private theorem comp_pre_appLE (f : Sp K ⟶ Sp k) (he : (Sp.pre f).EssFiniteType)
    (V : (Sp K).Opens) [Nontrivial Γ(Sp K, V)] :
    ((ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom.EssFiniteType := by
  obtain rfl := opens_top V
  rw [show f.appLE ⊤ ⊤ le_top = f.appTop from f.app_eq_appLE.symm,
    ← Sp.map_pre f]
  change ((ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (Sp.pre f))).appTop).hom.EssFiniteType
  rw [← ΓSpecIso_inv_naturality]
  exact he.comp (ft_inv K).essFiniteType

private lemma appLE_comp_preimages (p : Sp K ⟶ X) (f : X ⟶ Y) (π : Y ⟶ Sp k)
    (U : Y.Opens) :
    (π.appLE ⊤ U le_top ≫ f.app U) ≫ p.app (f ⁻¹ᵁ U) =
      (p ≫ f ≫ π).appLE ⊤ (p ⁻¹ᵁ f ⁻¹ᵁ U) le_top := by
  have e₁ : π.appLE ⊤ U le_top ≫ f.app U = (f ≫ π).appLE ⊤ (f ⁻¹ᵁ U) le_top :=
    (congrArg (fun a => π.appLE ⊤ U le_top ≫ a) (f.app_eq_appLE (U := U))).trans
      (Hom.appLE_comp_appLE f π ⊤ U (f ⁻¹ᵁ U) le_top le_rfl)
  have e₂ : (f ≫ π).appLE ⊤ (f ⁻¹ᵁ U) le_top ≫ p.app (f ⁻¹ᵁ U) =
      (p ≫ f ≫ π).appLE ⊤ (p ⁻¹ᵁ f ⁻¹ᵁ U) le_top :=
    (congrArg (fun a => (f ≫ π).appLE ⊤ (f ⁻¹ᵁ U) le_top ≫ a)
      (p.app_eq_appLE (U := f ⁻¹ᵁ U))).trans
      (Hom.appLE_comp_appLE p (f ≫ π) ⊤ (f ⁻¹ᵁ U) (p ⁻¹ᵁ f ⁻¹ᵁ U) le_top le_rfl)
  exact (congrArg (fun a => a ≫ p.app (f ⁻¹ᵁ U)) e₁).trans e₂

variable [CharZero k]

set_option maxHeartbeats 800000 in
private lemma finite_app_of_llp {p : Sp K ⟶ X} (hp : IntegralLLP p)
    (f : X ⟶ Y) [IsIntegralHom f] (π : Y ⟶ Sp k) [LocallyOfFiniteType π]
    (h : (Sp.pre (p ≫ f ≫ π)).EssFiniteType)
    (U : Y.Opens) (hU : IsAffineOpen U) : (f.app U).hom.Finite := by
  rcases subsingleton_or_nontrivial Γ(X, f ⁻¹ᵁ U) with _ | _
  · exact .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩
  have hi := injective_app hp (f ⁻¹ᵁ U)
  have := hi.nontrivial
  let := (isField_sections (p ⁻¹ᵁ f ⁻¹ᵁ U)).toField
  refine (IsIntegralHom.isIntegral_app f U hU).finite_of_into_field
    ((LocallyOfFiniteType.finiteType_appLE π (isAffineOpen_top _) hU le_top).comp
      (ft_inv k)) hi ?_
  change ((ΓSpecIso (.of k)).inv ≫
    ((π.appLE ⊤ U le_top ≫ f.app U) ≫ p.app _)).hom.EssFiniteType
  exact (appLE_comp_preimages p f π U).symm ▸
    comp_pre_appLE (p ≫ f ≫ π) h (p ⁻¹ᵁ f ⁻¹ᵁ U)

theorem finite_of_llp {p : Sp K ⟶ X} (hp : IntegralLLP p)
    (f : X ⟶ Y) [IsIntegralHom f] (π : Y ⟶ Sp k) [LocallyOfFiniteType π]
    (h : (Sp.pre (p ≫ f ≫ π)).EssFiniteType) : IsFinite f where
  toIsAffineHom := (inferInstance : IsIntegralHom f).toIsAffineHom
  finite_app U hU := finite_app_of_llp hp f π h U hU

namespace Scheme.Hom

lemma strictMono_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] :
    StrictMono f := by
  intro x y h
  have h1 : f y ⤳ f x := Specializes.map h.le f.continuous
  refine lt_iff_le_not_ge.mpr ⟨h1, fun h2 => h.ne ?_⟩
  have e := (h1.antisymm h2).eq.symm
  have := isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton (f y))
  have h' : (⟨y,rfl⟩ : f ⁻¹' {f y}) ⤳ ⟨x,e⟩ := (subtype_specializes_iff _ _).mpr h.le
  exact congrArg Subtype.val h'.eq.symm

lemma dim_le_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [topologicalKrullDim_eq, topologicalKrullDim_eq]
  exact Order.krullDim_le_of_strictMono f f.strictMono_of_locallyQuasiFinite

omit [CharZero k] in
lemma smooth_of_dim_le_one [PerfectField k] (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (hd : topologicalKrullDim X ≤ 1)
    (hn : ∀ x : X, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x)) :
    Smooth π := by
  refine smooth_iff_forall_smoothAt.mpr fun x => smoothAt_iff_regular.mpr ?_
  obtain ⟨_,_⟩ := hn x
  have h : Ring.KrullDimLE 1 (X.Os x) := Ring.krullDimLE_iff.mpr (by
    rw [Nat.cast_one]
    exact (ringKrullDim_stalk_eq_coheight x).trans_le ((coheight_le_dim x).trans hd))
  have : Ring.DimensionLEOne (X.Os x) :=
    ⟨fun {p} => (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h) p⟩
  let e := (π.pt (X.ptOs x)).toRingHom
  let := e.toAlgebra
  have : Algebra.EssFiniteType k (X.Os x) := (π.fpAt x).essFiniteType_affine
  have := Algebra.EssFiniteType.isNoetherianRing k (X.Os x)
  have : IsDedekindRing (X.Os x) := ⟨⟩
  have : IsDedekindDomain (X.Os x) := ⟨⟩
  have := IsDedekindDomain.isPrincipalIdealRing (X.Os x)
  infer_instance

theorem finite_fromNormalization (f : Sp K ⟶ X)
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] (he : (Sp.pre (f ≫ π)).EssFiniteType) :
    IsFinite f.fromNormalization :=
  finite_of_llp (IntegralLLP.toNormalization f) _ π (by simpa using he)

theorem normal_normalization (f : Sp K ⟶ X) (x : f.normalization) :
    IsDomain (f.normalization.Os x) ∧ IsIntegrallyClosed (f.normalization.Os x) :=
  normal_stalk_of_llp (IntegralLLP.toNormalization f) x

theorem smooth_fromNormalization_comp (f : Sp K ⟶ X)
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] (he : (Sp.pre (f ≫ π)).EssFiniteType)
    (hd : topologicalKrullDim X ≤ 1) :
    Smooth (f.fromNormalization ≫ π) := by
  have := f.finite_fromNormalization π he
  exact smooth_of_dim_le_one _
    (f.fromNormalization.dim_le_of_locallyQuasiFinite.trans hd) f.normal_normalization

omit [CharZero k] in
theorem essFiniteType_of_residue (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (x : X) [Algebra (X.residueField x) K] [FiniteDimensional (X.residueField x) K] :
    (Sp.pre ((Sp.map (algebraMap (X.residueField x) K) ≫ X.fromSpecResidueField x) ≫ π)
      ).EssFiniteType := by
  let u := algebraMap (X.residueField x) K
  let f := Sp.pre (X.fromSpecResidueField x ≫ π)
  have he : f.EssFiniteType := (π.fpAt x).essFiniteType_res
  erw [Category.assoc, ← Sp.map_pre (X.fromSpecResidueField x ≫ π), ← Sp.map_comp,
    Sp.pre_map]
  have hu : u.Finite := RingHom.finite_algebraMap.mpr inferInstance
  exact he.comp hu.to_finiteType.essFiniteType

end Scheme.Hom

end AlgebraicGeometry
