module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower

/-!
# Extension of tangent vectors (duals to differentials)
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]

lemma dual_ext {M : Type*} [AddCommGroup M] [Module N M] {f g : Ω[N⁄k] →ₗ[N] M}
    (h : ∀ x, f (dlog k (algebraMap K N x)) = g (dlog k (algebraMap K N x))) :
    f = g := by
  apply LinearMap.ext_on (span_dlog_of_algebraic k K N)
  rintro _ ⟨x, rfl⟩
  exact h x

open Module
omit [Algebra.IsAlgebraic K N] in
private theorem exists_dual (f : Dual K Ω[K⁄k]) :
    ∃ g : Dual N Ω[N⁄k], ∀ x, g (dlog k (algebraMap K N x)) =
      algebraMap K N (f (dlog k x)) := by
  obtain ⟨g, hg⟩ := exists_extend_dual N ((Algebra.linearMap K N).comp f)
  exact ⟨g, fun x => by rw [← map_dlog, hg]; rfl⟩

def extendDual : Dual K Ω[K⁄k] →ₗ[K] Dual N Ω[N⁄k] where
  toFun f := (exists_dual k K N f).choose
  map_add' f g := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.add_apply, (exists_dual k K N _).choose_spec]
  map_smul' r f := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.smul_apply, (exists_dual k K N _).choose_spec, Algebra.smul_def]

lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x

lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]

variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)

end OAI.NumberTheory.Vojta.Geometry
