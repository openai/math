module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Integral
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis

/-!
# Isomorphisms in integral coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IntegralBasis

open Module Function Matrix

variable {R K M V N W n : Type*}
  [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V] [Module R V]
  [AddCommGroup N] [Module R N] [AddCommGroup W] [Module K W] [Module R W]
  [IsScalarTower R K V] [IsScalarTower R K W] [IsDomain R] [IsFractionRing R K]
  {f : M →ₗ[R] V} {b : Basis n K V}
  {g : N →ₗ[R] W} {c : Basis n K W}
  [Fintype n] [DecidableEq n]
  (h : IntegralBasis f b) (h' : IntegralBasis g c)

lemma matrix_iff_coords (u : M → N) (v : V →ₗ[K] W) (hv : ∀ x, g (u x) = v (f x))
    (A : Matrix n n R) :
    A.map (algebraMap R K) = LinearMap.toMatrix b c v ↔
      ∀ x, h'.coords (u x) = A *ᵥ h.coords x := by
  refine ⟨fun hA x => (h.mulVec_coords h' v hA (hv x)).symm, fun hA => ?_⟩
  obtain ⟨B, hB⟩ := h.exists_matrix h' u v hv
  have he : A = B := mulVec_injective (funext (h.coords_surjective.forall.mpr fun x =>
    (hA x).symm.trans (h.mulVec_coords h' v hB (hv x)).symm))
  exact he.symm ▸ hB

include h h' in
theorem exists_GL (u : M → N) (hu : Surjective u) (v : V ≃ₗ[K] W) (hv : ∀ x, g (u x) = v (f x)) :
    ∃ A : GL n R, GeneralLinearGroup.map (algebraMap R K) A = LinearEquiv.toGL b c v := by
  obtain ⟨A, hA⟩ := h.exists_matrix h' u v.toLinearMap hv
  have : IsUnit A := by
    apply mulVec_surjective_iff_isUnit.mp
    rw [Surjective, (h'.coords_surjective.comp hu).forall]
    exact fun x => ⟨h.coords x, h.mulVec_coords h' _ hA (hv x)⟩
  exact ⟨this.unit, Units.ext hA⟩

end OAI.NumberTheory.Transcendence.IntegralBasis
