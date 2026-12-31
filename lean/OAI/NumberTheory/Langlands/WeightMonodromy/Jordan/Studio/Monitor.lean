module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.Basic
public import OAI.NumberTheory.Langlands.Jordan.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Monitoring spectra by polynomial ranks

Direct linear-algebra bridge for the output of presentations:
polynomial ranks persist through extension, and respect multiplicities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

open Module Polynomial Function
open scoped TensorProduct

variable {E K L M N : Type} [Field E] [Field K] [Field L]
  [AddCommGroup M] [Module K M]

def band (ι : E →+* K) (A : End K M) (p : E[X]) : ℕ :=
  finrank K (LinearMap.range (aeval A (p.map ι)))

private theorem factor [AddCommGroup N] [Module K N] (A : End K M)
    (π : M →ₗ[K] N) (j : N →ₗ[K] M)
    (sur : Surjective π) (inj : Injective j) (e : ∀ x, j (π x) = A x) :
    finrank K (LinearMap.range A) = finrank K N := by
  have r : LinearMap.range A = LinearMap.range j := by
    rw [← show j.comp π = A from LinearMap.ext e, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr sur, Submodule.map_top]
  rw [r]
  exact (LinearEquiv.ofInjective j inj).symm.finrank_eq

private theorem extend [Algebra K L] (A : End K M) :
    finrank L (LinearMap.range (A.baseChange L)) = finrank K (LinearMap.range A) := by
  let j := (LinearMap.range A).subtype
  refine (factor _ (A.rangeRestrict.baseChange L) (j.baseChange L)
    (LinearMap.baseChange_surjective L A.surjective_rangeRestrict)
    (Flat.lTensor_preserves_injective_linearMap j (Submodule.subtype_injective _)) ?_).trans
      (by rw [Module.finrank_baseChange])
  intro x
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
  rfl

private theorem multiple [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ)
    (A : End K M) (B : End K N) (e : M ≃ₗ[K] (Fin n → N))
    (h : ∀ x i, e (A x) i = B (e x i)) :
    finrank K (LinearMap.range A) = n * finrank K (LinearMap.range B) := by
  let π := LinearMap.piMap (fun _ : Fin n ↦ B.rangeRestrict)
  let j := LinearMap.piMap (fun _ : Fin n ↦ (LinearMap.range B).subtype)
  rw [factor A (π.comp e.toLinearMap) (e.symm.toLinearMap.comp j)]
  · rw [finrank_pi_fintype]; simp
  · change Surjective (π ∘ e)
    refine Surjective.comp ?_ e.surjective
    intro x
    choose y hy using fun i ↦ B.surjective_rangeRestrict (x i)
    exact ⟨y,funext hy⟩
  · refine e.symm.injective.comp (fun x y h ↦ funext fun i ↦ ?_)
    exact Subtype.ext (congrFun h i)
  · exact fun x ↦ e.symm_apply_eq.mpr (funext fun i ↦ (h x i).symm)

variable [AddCommGroup N] [Module L N]

private theorem intertwine [Algebra K L]
    (A : End K M) (B : End L N) (f : (L ⊗[K] M) →ₗ[L] N)
    (h : ∀ x, f (A.baseChange L x) = B (f x)) (p : K[X]) (x) :
    f (End.baseChangeHom K L M (aeval A p) x) =
      aeval B (p.map (algebraMap K L)) (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,map_add,map_add,LinearMap.add_apply,map_add,
      LinearMap.add_apply,hp,hq]
  | monomial n c =>
    have hh : f ((End.baseChangeHom K L M A ^ n) x) = (B ^ n) (f x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← ih]
        exact h _
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,aeval_C,aeval_X,aeval_C,aeval_X,
      AlgHom.commutes,IsScalarTower.algebraMap_apply K L,
      ← Algebra.smul_def,← Algebra.smul_def,LinearMap.smul_apply,map_smul,
      hh,LinearMap.smul_apply]

theorem through [Algebra K L] [FiniteDimensional L N]
    (n : ℕ) (A : End K M) (B : End L N) (e : (L ⊗[K] M) ≃ₗ[L] (Fin n → N))
    (h : ∀ x, e (A.baseChange L x) = LinearMap.piMap (fun _ ↦ B) (e x))
    (ι : E →+* K) (p : E[X]) :
    band ι A p = n * band ((algebraMap K L).comp ι) B p := by
  rw [band,band,← extend (L := L), ← map_map]
  apply multiple _ _ _ e
  intro x i
  exact intertwine A B ((LinearMap.proj i).comp e.toLinearMap)
    (fun y ↦ congrFun (h y) i) _ _

variable (ι : E →+* K) (A : End K M)

theorem band_one : band ι A 1 = finrank K M := by
  rw [band,Polynomial.map_one,map_one]
  exact factor (1 : End K M) .id .id bijective_id.surjective bijective_id.injective (fun _ ↦ rfl)

variable [FiniteDimensional K M]

theorem band_zero_iff (p : E[X]) : band ι A p = 0 ↔ aeval A (p.map ι) = 0 := by
  rw [band,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

theorem nullity (x : E) (n : ℕ) : Jordan.nullity A (ι x) n =
    band ι A 1 - band ι A ((X - C x)^n) := by
  rw [band_one,band, Jordan.nullity, End.genEigenspace_nat,
    Polynomial.map_pow, Polynomial.map_sub,map_X,map_C,map_pow,map_sub,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one]
  exact (Nat.eq_sub_of_add_eq' (LinearMap.finrank_range_add_finrank_ker _))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
