module

public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Detecting base change after a field extension
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IsBC
open Function

variable {K L : Type*} [Field K] [Field L] {τ : K →+* L}
  {M : Type*} [AddCommGroup M] [Module K M]
  {N : Type*} [AddCommGroup N] [Module L N]
  {M' : Type*} [AddCommGroup M'] [Module K M']
  {N' : Type*} [AddCommGroup N'] [Module L N']

lemma map_bijective_iff {f : M →ₛₗ[τ] N} {g : M' →ₛₗ[τ] N'}
    {a : M →ₗ[K] M'} {b : N →ₗ[L] N'}
    (h : IsBC τ f) (h' : IsBC τ g) (hs : ∀ x, b (f x) = g (a x)) :
    Bijective b ↔ Bijective a :=
  and_congr (h.map_injective_iff h' hs) (h.map_surjective_iff h' hs)

variable {g : M → N}

lemma bijective_of_bc (hg : IsBC τ g) (a : M' →ₗ[K] M)
    (h : IsBC τ (fun x => g (a x))) : Bijective a :=
  (map_bijective_iff (f := h.linearMap) (g := hg.linearMap) (b := LinearMap.id)
    h hg (fun _ => rfl)).mp bijective_id

lemma cancel_left {R : Type*} [CommRing R] {X : Type*} [AddCommGroup X] [Module R X]
    {σ : R →+* K} (hg : IsBC τ g) (f : X →ₛₗ[σ] M)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC σ f := by
  let := σ.toAlgebra
  let k := tensor R K X
  apply (k.iff_lift_bijective f).mpr
  exact hg.bijective_of_bc _ (k.of_comp (hg.linearMap.comp (k.lift f))
    (h.congr rfl (fun x => congrArg g (k.lift_apply f x).symm)))


lemma finite_iff (hg : IsBC τ g) : Module.Finite K M ↔ Module.Finite L N := by
  refine ⟨fun _ => hg.finite, fun _ => ?_⟩
  have := Module.Finite.finite_basis (hg.basis (Module.Free.chooseBasis K M))
  exact Module.Finite.of_basis (Module.Free.chooseBasis K M)

end OAI.NumberTheory.Transcendence.IsBC
