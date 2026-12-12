module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Integral
public import OAI.NumberTheory.Transcendence.Eff.Vector

/-! # Effective recognition of integral bases -/

public section

namespace OAI.NumberTheory.Transcendence.Effective.Vector
open Module (Basis)

lemma semi_integralBasis :
    Can (VIDX R K, ALL [CommRing R] [Field K],
      VGMOD R M V, ALL [Module K V],
      enumerate R ⟶ₑ addOps V ⟶ₑ smulOps R V ⟶ₑ semiEqE V ⟶ₑ
      getE (⊤ : Submodule R M) ⟶ₑ VIDX n, listAll n ⟶ₑ
      INPUT (f : M →ₗ[R] V) (b : Basis n K V), semi (IntegralBasis f b)) := by
  unfold IntegralBasis RespectsLattice
  eff

lemma can_integral_coords :
    Can (VIDX R K,
      ALL [CommRing R] [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K],
      VGMOD R M V, ALL [Module K V] [IsScalarTower R K V],
      enumerate R ⟶ₑ semiEqE K ⟶ₑ addOps K ⟶ₑ
      getE (algebraMap R K) ⟶ₑ VIDX n, decEqE n ⟶ₑ
      INPUT (f : M →ₗ[R] V) (b : Basis n K V),
      ALL h : IntegralBasis f b, getE h.coords) := by
  eff_intro' R K M V n f b h x i
  eff_search_eq fun z => algebraMap R K z = b.repr (f x) i
  · intro z
    simp only [← h.coords_apply, (IsFractionRing.injective R K).eq_iff]
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.Vector
