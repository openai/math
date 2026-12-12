module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Existence and genericity of affine spreads

For finitely many complex numbers, take the number field of algebraic constants
in their generated field. A suitable localization gives a standard-smooth
geometrically integral coordinate ring with the same bound on its field of
definition.
-/

noncomputable section
open scoped TensorProduct
open MvPolynomial Function

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

lemma connected (W : MarkedSpread) : IsConnected W.locus := by
  refine ⟨⟨_, W.generic_mem⟩, ?_⟩
  have := W.geometric ℂ
  have : IsDomain (ℂ ⊗[W.E] W.A) :=
    (Algebra.TensorProduct.comm W.E ℂ W.A).injective.isDomain _
  have : PreconnectedSpace (Sol (algebraMap W.E ℂ) W.A) := by
    let e : Sol (RingHom.id ℂ) (ℂ ⊗[W.E] W.A) ≃ₜ _ := Sol.tensorHomeomorph
    have : PreconnectedSpace (Sol (RingHom.id ℂ) (ℂ ⊗[W.E] W.A)) := Sol.preconnected_sol
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  unfold locus
  rw [← Sol.equivAlgHom.surjective.range_comp W.coord]
  exact isPreconnected_range (continuous_pi (fun i => Sol.continuous_apply _))

lemma aeval_eq_zero_of_injective {E F A L ι : Type} [Field E] [Field F] [CommRing A] [Nontrivial A] [Field L]
    [Algebra E F] [Algebra E A]
    [Algebra E L] [Algebra F L] [IsScalarTower E F L]
    [Algebra.IsIntegral E F] [IsDomain (A ⊗[E] F)]
    {x : A →ₐ[E] L} (hx : Injective x) (v : ι → A) (p : MvPolynomial ι F)
    (hp : aeval (x ∘ v) p = 0) (z : A →ₐ[E] L) : aeval (z ∘ v) p = 0 := by
  let f (z : A →ₐ[E] L) : A ⊗[E] F →ₐ[E] L :=
    Algebra.TensorProduct.lift z (IsScalarTower.toAlgHom ..) (fun _ _ => Commute.all ..)
  let t := eval₂ (Algebra.TensorProduct.includeRight (A := A)).toRingHom
    (fun i => v i ⊗ₜ[E] (1 : F)) p
  have e (z : A →ₐ[E] L) : f z t = aeval (z ∘ v) p := by
    refine (hom_eval₂ p _ (f z).toRingHom _).trans ?_
    rw [aeval_def]
    congr 1
    · ext c
      change f z (1 ⊗ₜ c) = _
      simp [f, Algebra.TensorProduct.lift_tmul]
    · funext i
      change f z (_ ⊗ₜ _) = z _
      simp [f, Algebra.TensorProduct.lift_tmul]
  suffices t = 0 by rw [← e, this, map_zero]
  suffices h : Injective (f x) from h (((e _).trans hp).trans (map_zero _).symm)

  let := x.toAlgebra
  let := (f x).toAlgebra
  have : IsScalarTower A (A ⊗[E] F) L := IsScalarTower.of_algebraMap_eq fun a => by
    change x a = f x (a ⊗ₜ[E] (1:F))
    simp [f, Algebra.TensorProduct.lift_tmul]
  exact Algebra.IsAlgebraic.injective_tower_top (R := A) (A ⊗[E] F) hx

lemma aeval_eq_zero_on_locus (W : MarkedSpread) {x : W.ι → ℂ} {p : MvPolynomial W.ι qbar} :
    x ∈ W.locus → aeval W.generic p = 0 → aeval x p = 0 := by
  let := (IntermediateField.inclusion W.le).toAlgebra
  have : IsScalarTower W.E qbar ℂ := .of_algebraMap_eq' rfl
  have := W.geometric qbar
  have : Algebra.IsIntegral W.E qbar := .tower_top ℚ
  rintro ⟨z, rfl⟩ hp
  exact aeval_eq_zero_of_injective (x := W.A.val) Subtype.val_injective W.P.val p hp z

lemma exists_standardSmooth_extension {E U : Type} [Field E] [CharZero E] [Field U] [Algebra E U]
    {K : IntermediateField E U}
    {B : Subalgebra E U} [Algebra.FiniteType E B] (h : B ≤ K.toSubalgebra) :
    ∃ A : Subalgebra E U, B ≤ A ∧ A ≤ K.toSubalgebra ∧ Algebra.IsStandardSmooth E A := by
  have : Algebra.FinitePresentation E B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt E (⊥ : Ideal B) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth E (FractionRing B)
    infer_instance
  obtain ⟨d, hd, sm⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth E (⊥ : Ideal B)
  change d ≠ 0 at hd
  let S := Localization.Away d
  let f : B →ₐ[E] K := Subalgebra.inclusion h
  have hf : Injective f := Subalgebra.inclusion_injective h
  have hu (y : Submonoid.powers d) : IsUnit (f y.val) := by
    obtain ⟨_,n,rfl⟩ := y
    exact ((map_ne_zero_iff f hf).mpr (pow_ne_zero n hd)).isUnit
  let g : S →ₐ[E] K := IsLocalization.liftAlgHom hu
  have ge (x : B) : g (algebraMap _ _ x) = f x := IsLocalization.lift_eq hu x
  have hg : Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    refine ⟨fun e => ?_, fun e => congrArg _ (hf e)⟩
    change f x = f y
    rw [← ge, ← ge, e]

  let j := K.val.comp g
  refine ⟨j.range, fun x hx => ⟨algebraMap B S ⟨x,hx⟩, ?_⟩,
    ?_, .of_algEquiv (AlgEquiv.ofInjective j (Subtype.val_injective.comp hg))⟩
  · exact congrArg K.val (ge _)
  · rintro _ ⟨x,rfl⟩
    exact (g x).2

lemma isDomain_tensor_of_relativeAlgebraicallyClosed {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (K : IntermediateField E ℂ)
    (hc : qbar ⊓ K.restrictScalars ℚ ≤ E)
    {A : Subalgebra E ℂ} (h : A ≤ K.toSubalgebra)
    (F : Type) [Field F] [Algebra E F] : IsDomain (A ⊗[E] F) := by
  have : IsDomain (K ⊗[E] F) := Groups.tensor_domain_of_regular fun x hx => by
    have hq : (x:ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr ((hx.algHom K.val).restrictScalars ℚ)
    exact ⟨⟨_, hc ⟨hq,x.prop⟩⟩, Subtype.ext rfl⟩
  let j : A →ₐ[E] K := Subalgebra.inclusion h
  exact Injective.isDomain (Algebra.TensorProduct.rTensor F j)
    (Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap (Subalgebra.inclusion_injective h))

lemma finiteDimensional_algebraicConstants (K : IntermediateField ℚ ℂ) [Algebra.EssFiniteType ℚ K] :
    FiniteDimensional ℚ ↥(qbar ⊓ K) := by
  let i := IntermediateField.inclusion (show qbar ⊓ K ≤ K from inf_le_right)
  have hi (x) : i x ∈ (algebraicClosure ℚ K).toSubalgebra :=
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff K.val Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp x.2.1))
  let j : ↥(qbar ⊓ K) →ₐ[ℚ] algebraicClosure ℚ K := i.codRestrict _ hi
  have := IntermediateField.finite_algebraicClosure ℚ K
  exact FiniteDimensional.of_injective j.toLinearMap fun _ _ h =>
    i.injective (congrArg Subtype.val h)

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MarkedSpread

/-- A marked spread can be chosen inside the field generated by the prescribed points. -/
public theorem MarkedSpreadSupply.holds : MarkedSpreadSupply where
  connected := MarkedSpread.connected
  generic_point := @MarkedSpread.aeval_eq_zero_on_locus
  exists_for {s} hs := by
    let K := IntermediateField.adjoin ℚ s
    let E := qbar ⊓ K
    have : Algebra.EssFiniteType ℚ K :=
      IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hs)
    have : FiniteDimensional ℚ E := finiteDimensional_algebraicConstants K
    let L := IntermediateField.extendScalars (show E ≤ K from inf_le_right)
    let B := Algebra.adjoin E s
    have : Algebra.FiniteType E B :=
      B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
    obtain ⟨A, hB, hA, sm⟩ := exists_standardSmooth_extension (show B ≤ L.toSubalgebra from
      Algebra.adjoin_le (IntermediateField.subset_adjoin ..))
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := sm.out
    let W : MarkedSpread := {
      E := E
      le := inf_le_left
      A := A
      geometric := isDomain_tensor_of_relativeAlgebraicallyClosed L le_rfl hA
      ι := ι
      σ := σ
      vars := Fintype.ofFinite ι
      rels := Fintype.ofFinite σ
      P := P }
    exact ⟨W, fun _ h => hB (Algebra.subset_adjoin h), hA⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
