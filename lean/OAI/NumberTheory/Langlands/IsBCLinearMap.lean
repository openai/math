module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import OAI.NumberTheory.Langlands.FiniteProjective
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-!
# Base change of linear maps

`IsBC.linearMap`: for finite projective source, formation of linear maps
commutes with base change. We use a dual basis (a decomposition of the
identity as a sum of rank-one maps).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {M' N' : Type} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  {σ : R →+* S} {f : M →ₛₗ[σ] M'}

/-- Induced map on homs. -/
noncomputable def IsBC.mapHom (hf : IsBC f) (g : N →ₛₗ[σ] N') :
    (M →ₗ[R] N) →ₛₗ[σ] (M' →ₗ[S] N') where
  toFun t := hf.lift (g.comp t)
  map_add' _ _ := hf.ext fun m => by simp
  map_smul' _ _ := hf.ext fun m => by simp

@[simp]
lemma IsBC.mapHom_apply (hf : IsBC f) (g : N →ₛₗ[σ] N') (t : M →ₗ[R] N) (m : M) :
    hf.mapHom g t (f m) = g (t m) :=
  hf.lift_apply (g.comp t) m

variable {g : N →ₛₗ[σ] N'} {ι : Type} [Fintype ι]
  {v : ι → M} {d : ι → M →ₗ[R] R}

lemma dual_basis_linearMap (h : ∀ m : M, ∑ i, d i m • v i = m) (t : M →ₗ[R] N) :
    ∑ i, LinearMap.smulRightₗ (d i) (t (v i)) = t := by
  ext m
  simpa [LinearMap.sum_apply] using congrArg t (h m)

lemma IsBC.map_dual_basis (hf : IsBC f) (h : ∀ m : M, ∑ i, d i m • v i = m) :
    ∀ m' : M', ∑ i, hf.mapHom σ.toSemilinearMap (d i) m' • f (v i) = m' := by
  have he :
      ∑ i, LinearMap.smulRightₗ (hf.mapHom σ.toSemilinearMap (d i)) (f (v i))
        = LinearMap.id := by
    refine hf.ext fun m => ?_
    simpa [LinearMap.sum_apply] using congrArg f (h m)
  intro m'
  simpa [LinearMap.sum_apply] using DFunLike.congr_fun he m'

lemma IsBC.mapHom_smulRight (hf : IsBC f) (g : N →ₛₗ[σ] N')
    (d : M →ₗ[R] R) (n : N) :
    hf.mapHom g (LinearMap.smulRightₗ d n) =
      LinearMap.smulRightₗ (hf.mapHom σ.toSemilinearMap d) (g n) :=
  hf.ext fun _ => by simp

lemma IsBC.linearMap (hf : IsBC f) (hg : IsBC g) (h : FiniteProjective R M) :
    IsBC (hf.mapHom g) := by
  obtain ⟨n, v, d, h⟩ := h.exists_dual_basis
  intro P _ _ k
  let d' i := hf.mapHom σ.toSemilinearMap (d i)
  let u i := hg.lift (k.comp (LinearMap.smulRightₗ (d i)))
  refine ⟨∑ i, u i ∘ₗ LinearMap.applyₗ (f (v i)), fun t => ?_, fun l hl => ?_⟩
  · rw [LinearMap.sum_apply]
    change ∑ i, u i (hf.mapHom g t (f (v i))) = _
    simp only [u, hf.mapHom_apply, hg.lift_apply, LinearMap.comp_apply]
    rw [← map_sum, dual_basis_linearMap h]
  · have hu (i) : u i = l ∘ₗ LinearMap.smulRightₗ (d' i) := by
      refine hg.ext fun m => ?_
      simp only [u, d', hg.lift_apply, LinearMap.comp_apply, ← hf.mapHom_smulRight, hl]
    refine LinearMap.ext fun t' => ?_
    rw [LinearMap.sum_apply]
    change _ = ∑ i, u i (t' (f (v i)))
    simp only [hu, LinearMap.comp_apply, ← map_sum]
    exact congrArg l (dual_basis_linearMap (hf.map_dual_basis h) t').symm

end OAI.NumberTheory.Langlands
