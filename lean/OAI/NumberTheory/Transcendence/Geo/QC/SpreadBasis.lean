module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.RingTheory.Localization.Free

/-!
# Spreading a basis

Repackage spreading of a basis to a smaller localization: the basis
spreads to any base-change module inverting a certain element.
Use a common-multiple condition to express the compatibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]
variable {σ : R →+* S} {f : M → N}

/-- A localization condition on the scalar map. -/
@[expose] def _root_.OAI.NumberTheory.Transcendence.Localizes (σ : R →+* S) (A : Submonoid R) : Prop :=
  letI := σ.toAlgebra
  IsLocalization A S

universe u v

lemma spread_basis [Module.FinitePresentation R M]
    (hf : IsBC σ f) {A : Submonoid R} (ha : Localizes σ A)
    {I : Type*} [Finite I] (b : Module.Basis I S N) :
    ∃ r ∈ A, ∀ {T : Type u} [CommRing T] (τ : R →+* T), IsUnit (τ r) →
      ∀ {P : Type v} [AddCommGroup P] [Module T P] (g : M → P), IsBC τ g →
      ∃ b' : Module.Basis I T P, ∀ i, ∃ s ∈ A, IsUnit (τ s) ∧
        ∃ x, f x = σ s • b i ∧ g x = τ s • b' i := by
  let := σ.toAlgebra
  have : IsLocalization A S := ha
  let : Module R N := Module.compHom N σ
  have : IsScalarTower R S N := .of_algebraMap_smul (fun _ _ => rfl)
  let l : M →ₗ[R] N := ⟨hf.linearMap.toAddHom, hf.map_smul⟩
  have : IsLocalizedModule A l :=
    (isLocalizedModule_iff_isBaseChange A S l).mpr (isBaseChange hf)
  obtain ⟨r,hr,c,hc⟩ :=
    Module.FinitePresentation.exists_basis_localizedModule_powers A l S b
  refine ⟨r,hr,?_⟩
  intro T _ τ ht P _ _ g hg
  let A' := Submonoid.powers r
  let v : Localization A' →+* T := IsLocalization.Away.lift r ht
  let ρ := algebraMap R (Localization A')
  have e r' : v (ρ r') = τ r' := IsLocalization.Away.lift_eq r ht r'
  have hg' : IsBC (v.comp ρ) g := (DFunLike.ext (v.comp ρ) _ e).symm ▸ hg
  have h : IsBC ρ (LocalizedModule.mkLinearMap A' M) :=
    (IsLocalizedModule.isBaseChange A' (Localization A') _).isBC
  obtain ⟨w,hw⟩ := h.exists_liftₛₗ v hg'.linearMap
  have bw : IsBC v w := h.of_comp w (hg'.congr rfl fun x => (hw x).symm)
  refine ⟨bw.basis c, fun i => ?_⟩
  rw [bw.basis_apply]
  obtain ⟨⟨x, s⟩, hs⟩ :=
    IsLocalizedModule.surj A' (LocalizedModule.mkLinearMap A' M) (c i)
  change (s : R) • c i = _ at hs
  refine ⟨s, Submonoid.powers_le.mpr hr s.2,
    (e s) ▸ (IsLocalization.map_units (Localization A') s).map v, x, ?_, ?_⟩
  · change l x = (s : R) • b i
    rw [← hc, ← map_smul, hs, ← LinearMap.comp_apply, LocalizedModule.lift_comp]
  · change hg'.linearMap x = _
    rw [← hw, ← hs, ← IsScalarTower.algebraMap_smul (Localization A'),
      LinearMap.map_smulₛₗ, e]

lemma spread_free [Module.FinitePresentation R M] [Module.Free S N] [Nontrivial S]
    (hf : IsBC σ f) {A : Submonoid R} (ha : Localizes σ A) :
    ∃ r ∈ A, ∀ {T : Type u} [CommRing T] (τ : R →+* T), IsUnit (τ r) →
      ∀ {P : Type v} [AddCommGroup P] [Module T P] (g : M → P), IsBC τ g →
      Module.Free T P := by
  have := hf.finite
  obtain ⟨r,hr,h⟩ := hf.spread_basis ha (Module.Free.chooseBasis S N)
  refine ⟨r,hr,fun τ ht _ _ _ g hg => ?_⟩
  obtain ⟨b,_⟩ := h τ ht g hg
  exact Module.Free.of_basis b

end OAI.NumberTheory.Transcendence.IsBC
