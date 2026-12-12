module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Geometry
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.LinearDisjoint

/-!
# Geometricity via the constants

A smooth affine domain in characteristic zero is geometrically
integral over its field of constants — here just taken in the
ring, since it's normal.

This builds on the proof of the return bounds. Uses in particular the project's
`tensor_domain_of_regular` (cf. also IteratedPeriods.MarkedSpreadExistence).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct
section

open Function

variable {E A B : Type} [Field E] [CommRing A] [Algebra E A]
  [CommRing B] [Algebra E B]

namespace Geometric

lemma domain (h : Geometric E A) : IsDomain A := by
  have := h E
  exact (Algebra.TensorProduct.rid E E A).symm.injective.isDomain _

lemma swap (h : Geometric E A) (F : Type) [Field F] [Algebra E F] :
    IsDomain (F ⊗[E] A) := by
  have := h F
  exact (Algebra.TensorProduct.comm E F A).injective.isDomain _

lemma of_injective (h : Geometric E B) (f : A →ₐ[E] B) (hf : Injective f) :
    Geometric E A := by
  intro F _ _
  have := h F
  apply Injective.isDomain (Algebra.TensorProduct.map f (AlgHom.id E F))
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf

lemma extend (h : Geometric E A) (F : Type) [Field F] [Algebra E F] :
    Geometric F (F ⊗[E] A) := by
  intro L _ _
  let := Algebra.compHom L (algebraMap E F)
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq' rfl
  have := h.swap L
  exact ((Algebra.TensorProduct.comm F _ _).trans
    (Algebra.TensorProduct.cancelBaseChange E F F L A)).injective.isDomain _

-- The next two proofs adapt domainTensor / domain_of_closed in
-- PeriodRelations/Third/AffineScheme (cf. Groups.Group.Splitting).
lemma of_algClosed [IsAlgClosed E] [CharZero E] [IsDomain A] : Geometric E A := by
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  refine of_injective ?_ (IsScalarTower.toAlgHom E A K) (IsFractionRing.injective A K)
  intro F _ _
  refine Groups.tensor_domain_of_regular fun x hx => ?_
  have hm : x ∈ algebraicClosure E K := hx.isIntegral
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure E K)] at hm

open Algebra.TensorProduct in
lemma descend {L : Type} [Field L] [Algebra E L]
    (h : Geometric L (L ⊗[E] A)) : Geometric E A := by
  intro F _ _
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[E] F)
  let M := (L ⊗[E] F) ⧸ m
  let : Field M := Ideal.Quotient.field _
  let i : F →ₐ[E] M := (Ideal.Quotient.mkₐ E m).comp includeRight
  have := h.swap M
  have : IsDomain (M ⊗[E] A) := (cancelBaseChange E L L M A).symm.injective.isDomain _
  have : IsDomain (F ⊗[E] A) := by
    apply Function.Injective.isDomain (map i (.id E A))
    exact Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap i.injective
  exact (Algebra.TensorProduct.comm E A F).injective.isDomain _

lemma no_field (h : Geometric E A) {L : Type} [Field L] [Algebra E L]
    [Algebra.IsAlgebraic E L] (f : L →ₐ[E] A) :
    Surjective (algebraMap E L) := by
  have := h.domain
  have := h.of_injective f f.injective L
  have hfield : IsField (L ⊗[E] L) :=
    Algebra.TensorProduct.isField_of_isAlgebraic _ _ _ (Or.inl inferInstance)
  let i := AlgHom.id E L
  have heq : i.fieldRange = ⊥ := by
    simpa using (IntermediateField.LinearDisjoint.of_isField' hfield i i).inf_eq_bot
  intro x
  have : x ∈ i.fieldRange := ⟨x, rfl⟩
  rw [heq] at this
  exact this

lemma of_constants [CharZero E] [IsDomain A] [Algebra.Smooth E A]
    (h : ∀ x : A, IsIntegral E x → ∃ c, algebraMap E A c = x) :
    Geometric E A := by
  have := Shared.isIntegrallyClosed_of_smooth E A
  let K := FractionRing A
  let i := IsScalarTower.toAlgHom E A K
  have hi : Injective i := IsFractionRing.injective A K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  refine of_injective ?_ i hi
  intro F _ _
  apply Groups.tensor_domain_of_regular
  intro x hx
  have hx' : IsIntegral E x := hx.isIntegral
  obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (show IsIntegral A x from hx'.tower_top)
  obtain ⟨c, rfl⟩ := h a ((isIntegral_algHom_iff i hi).mp hx')
  exact ⟨c, IsScalarTower.algebraMap_apply E A K c⟩

/-- Take the integral closure of the constants in A. -/
private lemma all_constants (E A : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (i : L →ₐ[E] A),
      Algebra.IsAlgebraic E L ∧ ∀ x : A, IsIntegral E x → x ∈ Set.range i := by
  have h : IsField (integralClosure E A) := isField_of_isIntegral_of_isField' (Field.toIsField E)
  refine ⟨_, h.toField, inferInstance, (integralClosure E A).val, inferInstance,
    fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

lemma of_map [CharZero E] [IsDomain A] [Algebra.Smooth E A] (h : Geometric E B)
    (f : A →ₐ[E] B) : Geometric E A := by
  obtain ⟨L, _, _, i, _, hi⟩ := all_constants E A
  refine of_constants fun x hx => ?_
  obtain ⟨y, rfl⟩ := hi x hx
  obtain ⟨c, rfl⟩ := h.no_field (f.comp i) y
  exact ⟨c, (i.commutes c).symm⟩

private lemma argument {L : Type} [Field L] [Algebra E L] [CharZero E]
    [IsDomain A] [Algebra.Smooth E A]
    (i : L →ₐ[E] A) (hi : ∀ x : A, IsIntegral E x → x ∈ Set.range i) :
    letI := i.toAlgebra
    IsScalarTower E L A ∧ FiniteDimensional E L ∧ Algebra.Smooth L A ∧ Geometric L A := by
  let := i.toAlgebra
  have ht : IsScalarTower E L A := .of_algebraMap_eq fun x => (i.commutes x).symm
  have hfd := finite_of_algHom_finiteType_of_isJacobsonRing i
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have : Algebra.FormallyUnramified E L := .of_isSeparable E L
  have hs : Algebra.Smooth L A := by
    have := Algebra.FormallySmooth.of_restrictScalars E L A
    have : Algebra.FinitePresentation L A := Algebra.FinitePresentation.of_finiteType.mp
      (Algebra.FiniteType.of_restrictScalars_finiteType E L A)
    exact {}
  refine ⟨ht, hfd, hs, of_constants fun x hx => hi x ?_⟩
  exact isIntegral_trans _ hx

lemma over_field {E : Type} [Field E] [CharZero E]
      {A : Type} [CommRing A] [IsDomain A] [Algebra E A] [Algebra.Smooth E A] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra L A),
      IsScalarTower E L A ∧ FiniteDimensional E L ∧ Algebra.Smooth L A ∧ Geometric L A := by
  obtain ⟨L, _, _, i, _, hi⟩ := all_constants E A
  exact ⟨_, _, _, i.toAlgebra, argument i hi⟩

lemma polish {F : Type} [Field F] [CharZero F]
      {E : IntermediateField ℚ F} [FiniteDimensional ℚ E]
      {A : Type} [CommRing A] [IsDomain A] [Algebra E A] [Algebra.Smooth E A]
      (x : A →ₐ[E] F) :
    ∃ (L : IntermediateField ℚ F) (h : E ≤ L) (_ : Algebra L A),
      FiniteDimensional ℚ L ∧ Algebra.Smooth L A ∧ Geometric L A ∧
      (∀ e, algebraMap E A e = algebraMap L A (IntermediateField.inclusion h e)) ∧
      (∀ c, x (algebraMap L A c) = (c : F)) := by
  obtain ⟨K, _, _, i, _, hi⟩ := all_constants E A
  let y := x.comp i
  let L := y.fieldRange
  let e : K ≃ₐ[E] L := y.equivFieldRange
  let j : L →ₐ[E] A := i.comp e.symm.toAlgHom
  have hj (a : A) (ha : IsIntegral E a) : a ∈ Set.range j := by
    obtain ⟨b, rfl⟩ := hi a ha
    exact ⟨e b, congrArg i (e.symm_apply_apply b)⟩
  let := j.toAlgebra
  obtain ⟨ht, hfd, hs, hg⟩ := argument j hj
  have hle : E ≤ L.restrictScalars ℚ := by
    intro z hz
    exact L.algebraMap_mem (⟨z, hz⟩ : E)
  refine ⟨_, hle, j.toAlgebra, ?_, hs, hg, IsScalarTower.algebraMap_apply E L A, ?_⟩
  · exact FiniteDimensional.trans ℚ E L
  · exact fun c => congrArg Subtype.val (e.apply_symm_apply c)

end Geometric

end

/-! ## Clopen summands -/

namespace Clopen

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {f : A →+* B}

lemma etale (h : Clopen f) : f.Etale := by
  let := f.toAlgebra
  obtain ⟨e, he, he'⟩ := h.kernel
  have : IsLocalization.Away (1 - e) B := by
    refine IsLocalization.away_of_isIdempotentElem he.one_sub ?_ h.surj
    rw [sub_sub_cancel]
    exact he'
  change Algebra.Etale A B
  exact .of_isLocalizationAway (1 - e)

lemma of_etale (hf : f.Etale) (hs : Function.Surjective f) : Clopen f := by
  let := f.toAlgebra
  have : Algebra.Etale A B := hf
  have hfg := Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B) hs
  refine ⟨hs, (Ideal.isIdempotentElem_iff_of_fg _ hfg).mp ?_⟩
  exact (Algebra.FormallyEtale.iff_of_surjective (R := A) (S := B) hs).mp inferInstance

lemma comp {g : B →+* C} (hg : Clopen g) (hf : Clopen f) : Clopen (g.comp f) :=
  of_etale (RingHom.Etale.stableUnderComposition _ _ hf.etale hg.etale)
    (hg.surj.comp hf.surj)

/-- Every irreducible component of a smooth affine is clopen. -/
lemma of_minimal (E : Type) [Field E] [Algebra E A] [Algebra.Smooth E A]
    {p : Ideal A} (hp : p ∈ minimalPrimes A) : Clopen (Ideal.Quotient.mk p) := by
  refine ⟨Ideal.Quotient.mk_surjective, ?_⟩
  have := Algebra.FiniteType.isNoetherianRing E A
  rw [Ideal.mk_ker]
  apply (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian p)).mp
  apply Ideal.eq_of_localization_maximal
  intro m hm
  rw [Ideal.map_mul]
  let φ := algebraMap A (Localization.AtPrime m)
  by_cases H : p.map φ = ⊤
  · rw [H, Ideal.mul_top]
  have : p.map φ = ⊥ := by
    have := (Shared.normal_stalk_of_smooth E m).1
    have hle : p ≤ RingHom.ker φ := by
      refine hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩ ?_
      intro x hx
      obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).mp
        (show φ x = 0 from hx)
      have hun : (u : A) ∉ p := fun hu' => H <| Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem φ hu') (IsLocalization.map_units _ u)
      exact (hp.1.1.mem_or_mem (hu.symm ▸ p.zero_mem)).resolve_left hun
    exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr hle)
  rw [this, Ideal.bot_mul]

end Clopen

attribute [local instance] RingHom.ker_isPrime

theorem Rocks.of_prerequisites : Rocks where
  polish := Geometric.polish
  field := Geometric.over_field
  summand {E A B} _ _ _ _ _ _ _ _ := by
    obtain ⟨p, hp, h⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker (algebraMap A B)))
    have := hp.1.1
    have hc := Clopen.of_minimal E hp
    exact ⟨A ⧸ p, inferInstance, inferInstance, inferInstance, hc,
      RingHom.etale_algebraMap.mp hc.etale,
      ⟨Ideal.Quotient.liftₐ p (Algebra.ofId A B) (fun _ hx => h hx)⟩⟩
  factor {E} _ _ {A B} _ _ _ _ _ f g := by
    have := g.domain
    obtain ⟨p, hp, h⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker f))
    have := hp.1.1
    have hc := Clopen.of_minimal E hp
    let q := Ideal.Quotient.liftₐ p f (fun _ hx => h hx)
    have : Algebra.Etale A (A ⧸ p) := RingHom.etale_algebraMap.mp hc.etale
    have hs : Algebra.Smooth E (A ⧸ p) := .comp E A _
    exact ⟨_, _, _, Ideal.Quotient.mkₐ E p, q, hs, g.of_map q, hc, hc.etale, rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
