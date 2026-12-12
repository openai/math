module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Amalgamation of valued fields

We give the usual commutative-algebra proof. On the tensor product
of valuation rings over the common base valuation ring:
pick a prime centered on the closed points, then localize there.
The result has the required maps, local and flat. Now take a point of the
total fraction ring, and a valuation ring dominating the local ring.
-/

namespace OAI.NumberTheory.Transcendence.RZ

universe u v w

namespace Amalgamate

open Algebra.TensorProduct IsLocalRing
open scoped TensorProduct

section

variable (R : Type u) (A : Type v) (B : Type w) [CommRing R]
  [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Module.Flat R A] [Module.Flat R B]

omit [Module.Flat R A] in
theorem flat_left : (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom.Flat :=
  RingHom.flat_algebraMap_iff (S := A ⊗[R] B) |>.mpr inferInstance

omit [Module.Flat R B] in
theorem flat_right : (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.Flat := by
  have he : (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom =
      (Algebra.TensorProduct.comm R B A).toAlgHom.toRingHom.comp
        (includeLeft : B →ₐ[R] _).toRingHom := by ext; simp
  rw [he]
  exact RingHom.Flat.comp (flat_left R B A)
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R B A).bijective)

omit [Module.Flat R A] [Module.Flat R B] in
theorem ringLift {C : Type*} [CommRing C] (f : A →+* C) (g : B →+* C)
    (e : ∀ x : R, g (algebraMap R B x) = f (algebraMap R A x)) :
    ∃ k : A ⊗[R] B →+* C, (∀ x, k (includeLeft (S := R) x) = f x) ∧
      ∀ y, k (includeRight y) = g y := by
  let : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  let i : A →ₐ[R] C := { f with commutes' := fun _ ↦ rfl }
  let j : B →ₐ[R] C := { g with commutes' := e }
  exact ⟨(lift i j (fun _ _ ↦ Commute.all _ _)).toRingHom, by simp [i], by simp [j]⟩

variable [IsLocalRing R] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap R B)]

omit [Module.Flat R A] [Module.Flat R B] in
theorem exists_prime :
    ∃ P : Ideal (A ⊗[R] B), P.IsPrime ∧
      (∀ x : A, ¬ IsUnit x → includeLeft (S := R) x ∈ P) ∧
      (∀ y : B, ¬ IsUnit y → includeRight y ∈ P) := by
  let C := ResidueField A ⊗[ResidueField R] ResidueField B
  let i : ResidueField A →ₐ[ResidueField R] C := includeLeft
  let j : ResidueField B →ₐ[ResidueField R] C := includeRight
  obtain ⟨k, hk, hk'⟩ := ringLift R A B (i.toRingHom.comp (residue A))
      (j.toRingHom.comp (residue B)) fun x ↦ by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← ResidueField.algebraMap_residue, AlgHom.commutes]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  refine ⟨m.comap k, inferInstance, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Ideal.mem_comap, hk, RingHom.comp_apply, (residue_eq_zero_iff x).mpr hx]; simp
  · rw [Ideal.mem_comap, hk', RingHom.comp_apply, (residue_eq_zero_iff y).mpr hy]; simp

theorem flat_amalgamation :
    ∃ (T : Type (max v w)) (_ : CommRing T) (_ : IsLocalRing T)
      (i : A →+* T) (j : B →+* T), i.Flat ∧ j.Flat ∧ IsLocalHom i ∧ IsLocalHom j ∧
        ∀ x : R, i (algebraMap R A x) = j (algebraMap R B x) := by
  obtain ⟨P, hP, hi, hj⟩ := exists_prime R A B
  let T := Localization.AtPrime P
  let c := algebraMap (A ⊗[R] B) T
  have hc : c.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ P.primeCompl)
  refine ⟨T, _, inferInstance, _, _, (flat_left R A B).comp hc, (flat_right R A B).comp hc,
    ⟨fun x hx ↦ ?_⟩, ⟨fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · by_contra h
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff T P _).mp hx) (hi x h)
  · by_contra h
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff T P _).mp hx) (hj x h)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]

end

section

variable {T : Type u} [CommRing T]

theorem flat_nzd {A : Type*} [CommRing A] (i : A →+* T) (hi : i.Flat)
    {x : A} (hx : x ∈ nonZeroDivisors A) : i x ∈ nonZeroDivisors T := by
  let := i.toAlgebra
  let : Module.Flat A T := hi
  have h : IsSMulRegular T x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  change IsLeftRegular (i x) at h
  exact IsRegular.mem_nonZeroDivisors ⟨h, fun {_ _} e ↦ h (by
    simpa only [mul_comm (i x)] using e)⟩

theorem point (T : Type u) [CommRing T] [IsLocalRing T] :
    ∃ (M : Type u) (_ : Field M) (V : ValuationSubring M)
      (f : T →+* V), IsLocalHom f ∧ ∀ x ∈ nonZeroDivisors T, (f x : M) ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (FractionRing T)
  let := Ideal.Quotient.field m
  obtain ⟨V, h, h'⟩ :=
    exists_factor_valuationRing ((Ideal.Quotient.mk m).comp (algebraMap T (FractionRing T)))
  refine ⟨_, _, V,
    ((Ideal.Quotient.mk m).comp (algebraMap T (FractionRing T))).codRestrict V h, h', fun x hx ↦ ?_⟩
  exact ((IsLocalization.map_units (M := nonZeroDivisors T) (FractionRing T) ⟨x,hx⟩).map
    (Ideal.Quotient.mk m)).ne_zero

theorem prolong {M K : Type*} [Field M] [Field K]
    {U : ValuationSubring M} (f : T →+* U) [IsLocalHom f]
    (hf : ∀ x ∈ nonZeroDivisors T, (f x : M) ≠ 0)
    {V : ValuationSubring K} (i : V →+* T) [IsLocalHom i] (hi : i.Flat) :
    ∃ j : K →+* M, U.comap j = V ∧ ∀ x : V, (f (i x) : M) = j x := by
  have hinj : Function.Injective (U.subtype.comp (f.comp i)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    exact hf _ (flat_nzd i hi (mem_nonZeroDivisors_of_ne_zero h)) hx
  exact ⟨IsFractionRing.lift hinj,
    (local_iff _ (f.comp i) (fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm)).mp
      inferInstance,
    fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm⟩

end

theorem algebra {k K : Type*} [Field k] [Field K]
    (f : k →+* K) {A : ValuationSubring k} {V : ValuationSubring K} (hf : V.comap f = A) :
    ∃ _ : Algebra A V, Module.Flat A V ∧ IsLocalHom (algebraMap A V) ∧
      ∀ x : A, (algebraMap A V x : K) = f x := by
  subst A
  let := (valuationMap (B := V) f le_rfl).toAlgebra
  refine ⟨this, ?_, inferInstanceAs (IsLocalHom (valuationMap (B := V) f le_rfl)),
    fun _ ↦ rfl⟩
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_algebraMap_injective]
  exact fun _ _ e ↦ Subtype.ext (f.injective (congrArg Subtype.val e))

end Amalgamate

variable {k : Type u} {K : Type v} {L : Type w} [Field k] [Field K] [Field L]

public theorem amalgamate (f : k →+* K) (g : k →+* L)
    {V : ValuationSubring K} {W : ValuationSubring L} (h : V.comap f = W.comap g) :
    ∃ (M : Type (max v w)) (_ : Field M) (U : ValuationSubring M)
      (i : K →+* M) (j : L →+* M), U.comap i = V ∧ U.comap j = W ∧ i.comp f = j.comp g := by
  let A := V.comap f
  obtain ⟨_, _, _, hi⟩ := Amalgamate.algebra (V := V) f rfl
  obtain ⟨_, _, _, hj⟩ := Amalgamate.algebra g h.symm
  obtain ⟨T, _, _, a, b, ha, hb, _, _, e⟩ := Amalgamate.flat_amalgamation A V W
  obtain ⟨M, _, U, s, _, hs⟩ := Amalgamate.point T
  obtain ⟨i, hi₁, hi₂⟩ := Amalgamate.prolong s hs a ha
  obtain ⟨j, hj₁, hj₂⟩ := Amalgamate.prolong s hs b hb
  refine ⟨M, _, U, i, j, hi₁, hj₁, IsLocalization.ringHom_ext (nonZeroDivisors A) ?_⟩
  ext x
  change i (f x) = j (g x)
  rw [← hi, ← hj, ← hi₂, ← hj₂, e]

/-- Extension of a valued embedding to an algebraic extension, when
the target is algebraically closed. -/
public theorem embed_algebraic (k : Type u) [Field k] [Algebra k K] [Algebra k L]
    [Algebra.IsAlgebraic k K] [IsAlgClosed L]
    {V : ValuationSubring K} {W : ValuationSubring L}
    (h : V.comap (algebraMap k K) = W.comap (algebraMap k L)) :
    ∃ σ : K →ₐ[k] L, W.comap σ.toRingHom = V := by
  obtain ⟨M, _, U, i, j, hi, hj, e⟩ := amalgamate _ _ h
  let := j.toAlgebra
  let := (j.comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a : K →ₐ[k] M := { i with commutes' := DFunLike.congr_fun e }
  let l : (K →ₐ[k] L) ≃ (K →ₐ[k] M) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits M L (fun _ ↦ IsAlgClosed.splits _)
  obtain ⟨σ, hσ⟩ := l.surjective a
  refine ⟨σ, ?_⟩
  rw [← hi, ← hj]
  ext x
  exact iff_of_eq (congrArg (· ∈ U) (DFunLike.congr_fun hσ x))

end OAI.NumberTheory.Transcendence.RZ
