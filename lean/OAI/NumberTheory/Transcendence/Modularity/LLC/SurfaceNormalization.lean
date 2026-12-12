module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceFlat
public import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Normalization of normal schemes -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

open Function

private lemma app_aux {A B F K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    (g : A →+* B) (i : B →+* K) (e : F →+* K)
    (hg : g.IsIntegral) (hi : Injective i)
    (sq : ∀ x, i (g x) = e (algebraMap A F x)) :
    (Surjective e → Bijective g) ∧
      (IsNoetherianRing A → CharZero K → e.Finite → g.Finite) := by
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hg⟩
  constructor
  · intro h
    let r := RingEquiv.ofBijective e ⟨e.injective, h⟩
    let j : B →ₐ[A] F := ⟨r.symm.toRingHom.comp i, fun x => by
      change r.symm (i (g x)) = _
      rw [sq]
      exact r.symm_apply_apply _⟩
    refine ⟨fun x y hxy => IsFractionRing.injective A F (e.injective ?_), fun b => ?_⟩
    · rw [← sq, ← sq, hxy]
    · obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
        ((Algebra.IsIntegral.isIntegral (R := A) b).map j)
      exact ⟨a, (r.symm.injective.comp hi) ((j.commutes a).trans ha)⟩
  · intro _ _ h
    let := e.toAlgebra
    let := (e.comp (algebraMap A F)).toAlgebra
    have : IsScalarTower A F K := .of_algebraMap_eq' rfl
    have : Module.Finite F K := h
    have := e.charZero
    have := IsIntegralClosure.finite A F K (integralClosure A K)
    let j : B →ₐ[A] K := ⟨i, sq⟩
    let k := j.codRestrict (integralClosure A K) fun b =>
      (Algebra.IsIntegral.isIntegral (R := A) b).map j
    change Module.Finite A B
    exact .of_injective k.toLinearMap fun _ _ hxy => hi (congrArg Subtype.val hxy)

private lemma normal_app (n : IsNormal Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    IsIntegrallyClosed Γ(Y, U) := by
  refine Shared.isIntegrallyClosed_of_stalk _ fun m hm => ?_
  let p : Sp Γ(Y, U) := ⟨m, inferInstance⟩
  obtain ⟨_, _⟩ := (normal_iff hU.fromSpec p).mp (n _)
  exact IsIntegrallyClosed.of_equiv
    (show (Sp Γ(Y, U)).Os p ≃+* _ from (StructureSheaf.stalkIso _ p).symm.toRingEquiv)

private lemma sub (U : X.Opens) (h : ∀ x, x ∉ U) : Subsingleton Γ(X, U) where
  allEq _ _ := X.germOs_ext (fun x hx => (h x hx).elim)

variable {K : Type} [Field K] [AlgebraicGeometry.IsIntegral Y]

private lemma app [AlgebraicGeometry.IsIntegral X] (n : IsNormal Y) (f : X ⟶ Y) [IsIntegralHom f]
    (x : X.pt K) (hx : x.support = genericPoint X)
    (hy : (f.pt x).support = genericPoint Y) (U : Y.Opens) (hU : IsAffineOpen U) :
    (Surjective ((f.pt x).evalOs' _ hy) → IsIso (f.app U)) ∧
    (IsLocallyNoetherian Y → CharZero K → ((f.pt x).evalOs' _ hy).Finite →
      (f.app U).hom.Finite) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  rcases isEmpty_or_nonempty U with h | h
  · have := sub U (fun z hz => h.false ⟨z, hz⟩)
    have := sub (f ⁻¹ᵁ U) (fun z hz => h.false ⟨f z, hz⟩)
    have surj : Surjective (f.app U).hom := fun _ => ⟨0, Subsingleton.elim ..⟩
    exact ⟨fun _ => ⟨fun _ _ _ => Subsingleton.elim .., surj⟩, fun _ _ _ => .of_surjective _ surj⟩
  have e : f (genericPoint X) = genericPoint Y := by
    simpa only [Scheme.pt.support_pt, hx] using hy
  have hg : genericPoint Y ∈ U :=
    (genericPoint_specializes _).mem_open U.isOpen (Classical.choice h).property
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_, show f (genericPoint X) ∈ U by rwa [e]⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have := normal_app n hU
  let j : X.functionField →+* K := x.evalOs' _ hx
  let i := j.comp (X.germToFunctionField (f ⁻¹ᵁ U)).hom
  let k : Y.functionField →+* K := (f.pt x).evalOs' _ hy
  have sq (s : Γ(Y, U)) :
      i ((f.app U).hom s) = k (algebraMap Γ(Y, U) Y.functionField s) := by
    change _ = ((f.pt x).evalOs' _ hy) (Y.germOs U _ hg s)
    rw [Scheme.pt.evalOs'_pt f x _ _ hx e, RingHom.comp_apply (x.evalOs' _ hx),
      f.mapOs'_germOs]
    rfl
  have res := app_aux _ _ _ (IsIntegralHom.isIntegral_app f U hU)
    (j.injective.comp (X.germToFunctionField_injective _)) sq
  exact ⟨res.1, fun _ => res.2 (IsLocallyNoetherian.component_noetherian ⟨U, hU⟩)⟩

lemma generic_support (y : Y.pt K) [IsDominant y.hom] : y.support = genericPoint Y := by
  symm
  apply max_eq generic_max
  refine specializes_iff_mem_closure.mpr (closure_mono ?_ (y.hom.denseRange _))
  rintro _ ⟨z, rfl⟩
  exact Set.mem_singleton_iff.mpr (congrArg y.hom (Subsingleton.elim ..))

omit [AlgebraicGeometry.IsIntegral Y] in
lemma generic_normalization (y : Y.pt K) :
    y.hom.fromNormalization (genericPoint _) = y.support := by
  let x : y.hom.normalization.pt K := ⟨y.hom.toNormalization⟩
  have : IsDominant x.hom := inferInstanceAs (IsDominant y.hom.toNormalization)
  have : y.hom.fromNormalization.pt x = y :=
    Scheme.pt.ext (Scheme.Hom.toNormalization_fromNormalization _)
  rw [← generic_support x, ← Scheme.pt.support_pt, this]

private lemma norm (n : IsNormal Y) (y : Y.pt K) (hy : y.support = genericPoint Y) :
    (Surjective (y.evalOs' _ hy) → IntegralLLP y.hom) ∧
    (IsLocallyNoetherian Y → CharZero K → (y.evalOs' _ hy).Finite →
      IsFinite y.hom.fromNormalization) := by
  let x : y.hom.normalization.pt K := ⟨y.hom.toNormalization⟩
  let f := y.hom.fromNormalization
  have : IsDominant x.hom := inferInstanceAs (IsDominant y.hom.toNormalization)
  have e : f.pt x = y := Scheme.pt.ext (Scheme.Hom.toNormalization_fromNormalization _)
  have hy' : (f.pt x).support = genericPoint Y := by rwa [e]
  have val : (f.pt x).evalOs' _ hy' = y.evalOs' _ hy := by simp only [e]
  rw [← val]
  have h := app n f x (generic_support x) hy'
  constructor
  · intro surj
    apply (IntegralLLP.iff_isIso _).mpr
    have cover : iSup (Subtype.val : Y.affineOpens → Y.Opens) = ⊤ := by
      refine top_unique fun y _ => ?_
      obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
        (show y ∈ (⊤ : Y.Opens) from trivial)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
    apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ cover).mpr
    intro U
    exact (isIso_morphismRestrict_iff_isIso_app _ U.property).mpr ((h _ U.property).1 surj)
  · intro noeth char fin
    exact ⟨fun _ hU => (h _ hU).2 noeth char fin⟩

lemma generic_llp (n : IsNormal Y) (y : Y.pt K) (hy : y.support = genericPoint Y)
    (surj : Surjective (y.evalOs' _ hy)) : IntegralLLP y.hom :=
  (norm n y hy).1 surj

lemma finite_normalization (n : IsNormal Y) [IsLocallyNoetherian Y] [CharZero K]
    (y : Y.pt K) (hy : y.support = genericPoint Y) (fin : (y.evalOs' _ hy).Finite) :
    IsFinite y.hom.fromNormalization :=
  (norm n y hy).2 inferInstance inferInstance fin

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
