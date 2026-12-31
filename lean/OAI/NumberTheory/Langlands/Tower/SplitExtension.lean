module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite

/-!
# A splitting cover

We use the absolute integral closure of a normal domain of characteristic zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open Polynomial

structure SplitExtension (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Prop where
  integral : Algebra.IsIntegral A B
  faithful : Function.Injective (algebraMap A B)
  root : ∀ p : B[X], p.Monic → 0 < p.degree → ∃ b, p.eval b = 0
  orbit : ∀ b, (Set.range fun g : B ≃ₐ[A] B => g b).Finite
  invariant : ∀ b, (∀ g : B ≃ₐ[A] B, g b = b) → b ∈ Set.range (algebraMap A B)

theorem lift_integral_point {A B C : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hf : Function.Injective (algebraMap A B)) [Field C]
    [IsAlgClosed C] (x : A →+* C) :
    ∃ y : B →+* C, ∀ a, y (algebraMap A B a) = x a := by
  let P := RingHom.ker x
  have : P.IsPrime := RingHom.ker_isPrime x
  obtain ⟨Q, -, _, hQ⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    rw [Ideal.under, Ideal.comap_bot_of_injective _ hf]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQ.symm⟩
  have : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let : Algebra (A ⧸ P) C := x.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) C :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr x.kerLift_injective
  let y : (B ⧸ Q) →ₐ[A ⧸ P] C := IsAlgClosed.lift
  exact ⟨y.toRingHom.comp (Ideal.Quotient.mk Q), fun a => y.commutes (Ideal.Quotient.mk P a)⟩

private theorem finite_orbit {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [IsDomain B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    (b : B) : (Set.range fun g : B ≃ₐ[A] B => g b).Finite := by
  classical
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  change (aeval b) p = 0 at hpb
  apply (p.aroots B).toFinset.finite_toSet.subset
  rintro _ ⟨g, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots, aeval_algHom_apply, hpb, map_zero]
  exact ⟨hp.ne_zero, rfl⟩

private theorem split_intClosure (A K L : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [IsAlgClosed L] [IsGalois K L] :
    SplitExtension A (integralClosure A L) := by
  let B := integralClosure A L
  have hiL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hi : Function.Injective (algebraMap A B) := fun a _ h => hiL (congrArg (↑· : B → L) h)
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  refine ⟨inferInstance, hi, ?_, finite_orbit, ?_⟩
  · intro p hm hp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L p hp.ne'
    let b : B := ⟨x, isIntegral_trans (A := B) _ ⟨p, hm, hx⟩⟩
    refine ⟨b, FaithfulSMul.algebraMap_injective B L ?_⟩
    rw [← eval₂_at_apply, map_zero]
    exact hx
  · intro b hb
    have : ∀ g : L ≃ₐ[K] L, g b = (b : L) := by
      intro g
      let f := g.restrictScalars A
      let r : B ≃ₐ[A] B := (f.subalgebraMap B).trans
        (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv f))
      exact congrArg (↑· : B → L) (hb r)
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr this
    have hik : IsIntegral A k := IsIntegral.tower_bot (algebraMap K L).injective (hk ▸ b.property)
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hik
    exact ⟨a, Subtype.ext ((IsScalarTower.algebraMap_apply A K L a).trans hk)⟩

theorem exists_splitExtension (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [IsIntegrallyClosed A] :
    ∃ B : Type, ∃ _ : CommRing B, ∃ _ : Algebra A B, SplitExtension A B := by
  let K := FractionRing A
  let L := AlgebraicClosure K
  exact ⟨_, _, _, split_intClosure A K L⟩

end OAI.NumberTheory.Langlands.Tower
