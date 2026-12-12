module

public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Finite group covers and lifting

Auxiliary algebra for connectivity/density: an injective finite map of domains
from a normal domain (char zero) admits an integral extension which has a finite
group action with precisely the base ring in the invariants.
-/

noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence

variable {R S : Type*} [CommRing R] [CommRing S]

section lift

variable {K : Type*} [Field K] [IsAlgClosed K]

public theorem lift_algClosed_of_integral {f : R →+* S} (hf : f.IsIntegral)
    (x : R →+* K) (hx : RingHom.ker f ≤ RingHom.ker x) :
    ∃ y : S →+* K, y.comp f = x := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  let P := RingHom.ker x
  have : P.IsPrime := RingHom.ker_isPrime x
  obtain ⟨Q,-,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S) hx
  have : Q.LiesOver P := ⟨e.symm⟩
  let : Algebra (R ⧸ P) K := x.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr x.kerLift_injective
  let g : S ⧸ Q →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a =>
    g.commutes (Ideal.Quotient.mk P a)⟩

end lift

section cover

universe u

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

@[expose] public def HasInvariantCover : Prop :=
  ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (i : S →ₐ[R] T),
    IsDomain T ∧ Algebra.IsIntegral R T ∧ Injective (algebraMap R T) ∧
    Finite (T ≃ₐ[R] T) ∧ Algebra.IsInvariant R T (T ≃ₐ[R] T) ∧
    Injective i ∧ i.toRingHom.IsIntegral

variable [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] [Algebra.IsIntegral R S]

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem cover_of_embeds (L : Type u) [Field L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L] (f : S →ₐ[R] L) :
    HasInvariantCover R S := by
  have hinj : Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let T := integralClosure R L
  let i : S →ₐ[R] T := f.codRestrict T (fun s =>
    (Algebra.IsIntegral.isIntegral s).map f)
  have hinj' : Injective (algebraMap R T) := fun _ _ e => hinj (congrArg Subtype.val e)
  have := IsIntegralClosure.isFractionRing_of_finite_extension R K L T
  refine ⟨T, inferInstance, inferInstance, i, inferInstance, inferInstance, hinj',
    Finite.of_equiv _ (galRestrict R K L T).toEquiv,
    Algebra.isInvariant_of_isGalois' R K L T, ?_⟩
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq (fun r => (i.commutes r).symm)
  exact ⟨Algebra.IsAlgebraic.injective_tower_top S hinj',
    (show Algebra.IsIntegral S T from Algebra.IsIntegral.tower_top R).1⟩

theorem cover_galois (L : Type u) [Field L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [IsAlgClosed L] [IsGalois K L]
    [Algebra.FiniteType R S] (hinj : Injective (algebraMap R S)) :
    HasInvariantCover R S := by
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.IsTorsionFree R L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let f : S →ₐ[R] L := IsAlgClosed.lift
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let E := FiniteGaloisIntermediateField.adjoin K (f '' t)
  apply cover_of_embeds R S K E
  let A := E.toIntermediateField.toSubalgebra.restrictScalars R
  have h : ⊤ ≤ A.comap f := by
    rw [← ht, Algebra.adjoin_le_iff]
    exact fun _ hx => FiniteGaloisIntermediateField.subset_adjoin K _ ⟨_,hx,rfl⟩
  exact f.codRestrict A (fun x => h Algebra.mem_top)

public theorem hasInvariantCover [Algebra.FiniteType R S] [CharZero R]
    (hinj : Injective (algebraMap R S)) : HasInvariantCover R S := by
  let F := FractionRing R
  exact cover_galois R S F (AlgebraicClosure F) hinj

end cover

/-- Two sums of characters agreeing have the same support. -/
public theorem match_ringHom_of_sum [IsDomain S] [CharZero S] {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} (f : ι → R →+* S) (g : κ → R →+* S)
    (h : ∀ r, (∑ i ∈ s, f i r) = ∑ j ∈ t, g j r)
    {i} (hi : i ∈ s) : ∃ j ∈ t, g j = f i := by
  classical
  have lin : LinearIndependent S (fun x : R →+* S => (x : R → S)) :=
    (linearIndependent_monoidHom ..).comp RingHom.toMonoidHom
      (fun _ _ e => RingHom.ext (DFunLike.congr_fun e :))
  have e : (∑ i ∈ s, Finsupp.single (f i) (1 : S)) =
      ∑ j ∈ t, Finsupp.single (g j) (1 : S) := by
    apply lin
    ext
    simpa [Finsupp.linearCombination_single] using h _
  have := DFunLike.congr_fun e (f i)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
    Nat.cast_inj] at this
  rw [← Finset.filter_nonempty_iff, ← Finset.card_pos, ← this]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

variable [Algebra R S]

/-- With finite automorphism group and no extra invariants, geometric fibers are
orbits (char zero). -/
public theorem invariant_transitive [Finite (S ≃ₐ[R] S)] [Algebra.IsInvariant R S (S ≃ₐ[R] S)]
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (x y : S →+* K)
    (e : x.comp (algebraMap R S) = y.comp (algebraMap R S)) :
    ∃ g : S ≃ₐ[R] S, ∀ s, x (g s) = y s := by
  let := Fintype.ofFinite (S ≃ₐ[R] S)
  have he (s : S) : (∑ g : S ≃ₐ[R] S, y (g s)) = ∑ g : S ≃ₐ[R] S, x (g s) := by
    obtain ⟨r,er⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := S ≃ₐ[R] S)
      (∑ g : S ≃ₐ[R] S, g s) (fun a => by
        change a _ = _
        rw [map_sum]
        exact Equiv.sum_comp (Equiv.mulLeft a) (fun g => g s))
    rw [← map_sum, ← map_sum, ← er]
    exact DFunLike.congr_fun e.symm r
  obtain ⟨g,-,h⟩ := match_ringHom_of_sum (t := Finset.univ)
    (fun g : S ≃ₐ[R] S => y.comp g.toAlgHom.toRingHom)
    (fun g : S ≃ₐ[R] S => x.comp g.toAlgHom.toRingHom)
    he (Finset.mem_univ 1)
  exact ⟨g, DFunLike.congr_fun h⟩

end OAI.NumberTheory.Transcendence
