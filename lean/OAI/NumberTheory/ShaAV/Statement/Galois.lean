module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# Absolute Galois group maps

A `Lift k K L` bundles a `k`-embedding `K → L` and an extension to the
algebraic closures. We use it to specify all maps involved in localization.
Helpers for continuity follow the strategy of `ShaFiniteness.Statement`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

open Filter Topology

/-- For a characteristic-zero field `K`, the absolute Galois group.
We use the Krull topology. -/
abbrev GK (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

/-- Embedding and lift, for extension fields of `k`. -/
@[ext] structure Lift (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] where
  base : K →ₐ[k] L
  top : AlgebraicClosure K →ₐ[k] AlgebraicClosure L
  comm : ∀ x, top (algebraMap K _ x) = algebraMap L _ (base x)

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M]

/-- View an absolute Galois element as a hom fixing the smaller field `k`. -/
def galHom (k : Type) [Field k] [Algebra k K] (σ : GK K) :
    AlgebraicClosure K →ₐ[k] AlgebraicClosure K :=
  σ.toAlgHom.restrictScalars k

lemma galHom_apply (σ : GK K) (x) : galHom k σ x = σ x := rfl

open IntermediateField in
lemma eventually_fixed (x : AlgebraicClosure K) :
    ∀ᶠ σ : GK K in 𝓝 1, σ x = x := by
  refine (krullTopology_mem_nhds_one_iff ..).mpr
    ⟨adjoin K {x}, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  exact fun σ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
    (mem_adjoin_simple_self K x)

lemma embeddings_differ (f g : AlgebraicClosure K →ₐ[k] L)
    (h : ∀ x, f (algebraMap K _ x) = g (algebraMap K _ x)) :
    ∃ σ : GK K, ∀ x, f (σ x) = g x := by
  letI := f.toRingHom.toAlgebra
  letI := (f.toRingHom.comp (algebraMap K _)).toAlgebra
  haveI : IsScalarTower K (AlgebraicClosure K) L :=
    .of_algebraMap_eq fun _ => rfl
  let i : AlgebraicClosure K →ₐ[K] L := { g.toRingHom with commutes' := fun x => (h x).symm }
  exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩

lemma extend_embedding [IsAlgClosed L] (f : K →ₐ[k] L) :
    ∃ g : AlgebraicClosure K →ₐ[k] L, ∀ x, g (algebraMap K _ x) = f x := by
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k K L := .of_algebraMap_eq fun x => (f.commutes x).symm
  let g : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  exact ⟨g.restrictScalars k, g.commutes⟩

namespace Lift

/-- Choose a lift. -/
def of (f : K →ₐ[k] L) : Lift k K L where
  base := f
  top := (extend_embedding ((IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f)).choose
  comm := (extend_embedding ((IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f)).choose_spec

lemma of_base (f : K →ₐ[k] L) : (of f).base = f := rfl

variable (f : Lift k K L)

lemma exists_res (σ : GK L) :
    ∃ τ : GK K, ∀ x, f.top (τ x) = σ (f.top x) := by
  apply embeddings_differ f.top ((galHom k σ).comp f.top)
  intro x
  rw [AlgHom.comp_apply, galHom_apply, f.comm, AlgEquiv.commutes]

/-- Restrict an automorphism via `f.top`. -/
def res : GK L →* GK K :=
  MonoidHom.mk' (fun σ => (f.exists_res σ).choose) (by
    intro σ τ
    ext x
    apply (show Function.Injective f.top from f.top.injective)
    rw [AlgEquiv.mul_apply, (f.exists_res σ).choose_spec, (f.exists_res τ).choose_spec,
      (f.exists_res (σ * τ)).choose_spec]
    rfl)

lemma res_spec (σ : GK L) (x) : f.top (f.res σ x) = σ (f.top x) :=
  (f.exists_res σ).choose_spec x

lemma continuous_res : Continuous f.res := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ..).mp hs
  let b := Module.finBasis K E
  have hevent : ∀ᶠ σ : GK L in 𝓝 1, ∀ i, σ (f.top (b i)) = f.top (b i) :=
    eventually_all.mpr fun _ => eventually_fixed _
  change ∀ᶠ σ in 𝓝 1, f.res σ ∈ s
  filter_upwards [hevent] with σ hσ
  have eq : ((f.res σ).toAlgHom.comp E.val).toLinearMap = E.val.toLinearMap :=
    b.ext fun i => f.top.injective ((f.res_spec σ (b i)).trans (hσ i))
  exact h ((E.mem_fixingSubgroup_iff _).mpr fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

/-- Compose lifts. -/
def comp (g : Lift k L M) (f : Lift k K L) : Lift k K M where
  base := g.base.comp f.base
  top := g.top.comp f.top
  comm x := by rw [AlgHom.comp_apply, AlgHom.comp_apply, f.comm, g.comm]

lemma res_comp (g : Lift k L M) (f : Lift k K L) (σ : GK M) :
    (g.comp f).res σ = f.res (g.res σ) := by
  ext x
  apply (g.comp f).top.injective
  refine ((g.comp f).res_spec σ x).trans ?_
  change σ (g.top (f.top x)) = g.top (f.top _)
  rw [f.res_spec, g.res_spec]

/-- Identity lift. -/
def id (k K : Type) [Field k] [Field K] [Algebra k K] : Lift k K K where
  base := AlgHom.id _ _
  top := AlgHom.id _ _
  comm _ := rfl

lemma res_id (σ : GK K) : (id k K).res σ = σ := by
  ext x
  exact (id k K).res_spec σ x

lemma exists_conjugate (g : Lift k K L) (h : f.base = g.base) :
    ∃ τ : GK K, ∀ x, f.top (τ x) = g.top x :=
  embeddings_differ _ _ (by intro; rw [f.comm, g.comm, h])

lemma conjugate_res (g : Lift k K L) {τ : GK K}
    (h : ∀ x, f.top (τ x) = g.top x) (σ : GK L) :
    f.res σ * τ = τ * g.res σ := by
  ext x
  apply (show Function.Injective f.top from f.top.injective)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, f.res_spec, h, h, g.res_spec]

end Lift

end SAV
