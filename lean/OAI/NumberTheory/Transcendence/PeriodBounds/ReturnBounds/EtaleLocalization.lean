module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericDegree
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import Mathlib.RingTheory.Smooth.Flat

/-!
# Localize to finite étale

Some helpers for shrinking. This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Localization Module
open scoped TensorProduct

variable {A B C : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Finite étale after inverting d. -/
@[expose] def Clean (d : A) (B : Type) [CommRing B] [Algebra A B] : Prop :=
  Module.Finite (Away d) (Away d ⊗[A] B) ∧
  Algebra.Etale (Away d) (Away d ⊗[A] B)

theorem exists_clean [GenericEtale] [IsDomain A] [IsDomain B] [CharZero A] [IsNoetherianRing A]
    [Algebra.FiniteType A B] (h : 0 < finrank A B) :
    ∃ d : A, d ≠ 0 ∧ Clean d B := by
  have := algebraic_finrank_pos h
  have := (faithfulSMul_iff_algebraMap_injective A B).mpr (injective_finrank_pos h)
  exact GenericEtale.exists_finite_etale A B

namespace Clean

variable {d : A}

lemma algebra [CommRing C] [Algebra A C] (hc : IsUnit (algebraMap A C d)) :
    ∃ _ : Algebra (Away d) C, IsScalarTower A (Away d) C :=
  letI : Algebra (Away d) C := (IsLocalization.Away.lift d hc).toAlgebra
  ⟨_, .of_algebraMap_eq fun _ =>
    (IsLocalization.Away.lift_eq d hc _).symm⟩

lemma baseChange (h : Clean d B) [CommRing C] [Algebra A C] (hc : IsUnit (algebraMap A C d)) :
    Module.Finite C (C ⊗[A] B) ∧ Algebra.Etale C (C ⊗[A] B) := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := algebra hc
  let e := Algebra.TensorProduct.cancelBaseChange A (Away d) C C B
  exact ⟨.equiv e.toLinearEquiv, .of_equiv e⟩

lemma mono (h : Clean d B) {e : A} (he : d ∣ e) : Clean e B :=
  h.baseChange (isUnit_of_dvd_unit (map_dvd _ he) (IsLocalization.Away.algebraMap_isUnit e))

lemma etale (h : Clean d B) : Algebra.Etale A (Away d ⊗[A] B) :=
  have := h.2
  have : Algebra.Etale A (Away d) := .of_isLocalizationAway d
  .comp A (Away d) _

private lemma degree_aux [CommRing C] [IsDomain C] [Algebra A C]
    (D : Type) [CommRing D] [IsDomain D] [Algebra A D] [FaithfulSMul A D]
    [Module.Finite D (D ⊗[A] B)] [Algebra.Etale D (D ⊗[A] B)]
    [Algebra D C] [IsScalarTower A D C] :
    finrank C (C ⊗[A] B) = finrank A B := by
  rw [← (Algebra.TensorProduct.cancelBaseChange A D C C B).toLinearEquiv.finrank_eq,
    finrank_finite_flat]
  exact (TensorProduct.isBaseChange A B D).finrank_eq

variable [IsDomain A]

lemma degree (h : Clean d B) [CommRing C] [IsDomain C] [Algebra A C]
    (hc : IsUnit (algebraMap A C d)) :
    finrank C (C ⊗[A] B) = finrank A B := by
  have hd : Submonoid.powers d ≤ nonZeroDivisors A :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map hc.ne_zero))
  have : IsDomain (Away d) := IsLocalization.isDomain_localization hd
  have := (faithfulSMul_iff_algebraMap_injective A (Away d)).mpr (IsLocalization.injective _ hd)
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := algebra hc
  exact degree_aux (Away d)

lemma card (h : Clean d B) [Field C] [IsAlgClosed C] [Algebra A C]
    (hc : IsUnit (algebraMap A C d)) : Nat.card (B →ₐ[A] C) = finrank A B := by
  obtain ⟨_, _⟩ := h.baseChange hc
  rw [Nat.card_congr (AlgHom.liftEquiv A C B C), etale_card, h.degree hc]

end Clean

lemma domain_away [IsDomain B] {d : A} (hd : algebraMap A B d ≠ 0) :
    IsDomain (Away d ⊗[A] B) := by
  let : Algebra B (Away d ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have h : Algebra.algebraMapSubmonoid B (Submonoid.powers d) ≤ nonZeroDivisors B := by
    rintro _ ⟨_, ⟨n,rfl⟩,rfl⟩
    rw [map_pow]
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hd) _
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _ h

open Algebra.TensorProduct

lemma domain_base [Field C] [Algebra A C] {d : A}
    (h : IsDomain (C ⊗[A] (Away d ⊗[A] B))) :
    IsUnit (algebraMap A C d) ∧ IsDomain (C ⊗[A] B) := by
  let R := C ⊗[A] (Away d ⊗[A] B)
  let : CommRing R := inferInstance
  have h₁ : IsUnit (algebraMap A R d) := by
    let f : Away d →ₐ[A] C ⊗[A] (Away d ⊗[A] B) := includeRight.comp includeLeft
    rw [← f.commutes]
    exact (IsLocalization.Away.algebraMap_isUnit d).map _
  rw [IsScalarTower.algebraMap_apply A C] at h₁
  have unit := isUnit_iff_ne_zero.mpr (ne_zero_of_map h₁.ne_zero)
  obtain ⟨_, _⟩ := Clean.algebra unit
  refine ⟨unit, ?_⟩
  -- C ⊗ B is now a retract of R.
  let i : C ⊗[A] B →ₐ[C] C ⊗[A] (Away d ⊗[A] B) := map (AlgHom.id C C) includeRight
  let p : C ⊗[A] (Away d ⊗[A] B) →ₐ[C] C ⊗[A] B :=
    lift includeLeft (lift (includeLeft.comp (IsScalarTower.toAlgHom A (Away d) C))
      includeRight (fun _ _ => .all ..)) (fun _ _ => .all ..)
  have : p.comp i = AlgHom.id C _ := by ext; simp [p, i]
  exact Function.Injective.isDomain i
    (Function.LeftInverse.injective (DFunLike.congr_fun this))

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
