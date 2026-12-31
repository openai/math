module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.LatStatement
public import OAI.NumberTheory.Langlands.AG.Power
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Geometric points and integral covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function

open RingHom Ideal

variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]
variable [Algebra A B]
variable {E : Type} [Field E]

/-- Lying over, on geometric points. -/
lemma lift_geo [Algebra.IsIntegral A B] [IsAlgClosed E] (v : A →+* E) (J : Ideal B)
    (h : J.comap (algebraMap A B) ≤ ker v) :
    ∃ u : B →+* E, u.comp (algebraMap A B) = v ∧ J ≤ ker u := by
  have : (ker v).IsPrime := ker_isPrime _
  obtain ⟨P, hJ, hP, e⟩ := exists_ideal_over_prime_of_isIntegral _ _ h
  have : P.LiesOver (ker v) := ⟨e.symm⟩
  let := v.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ ker v) E :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr v.kerLift_injective
  let φ : (B ⧸ P) →ₐ[A ⧸ ker v] E := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · ext a
    exact φ.commutes (Ideal.Quotient.mk (ker v) a)
  · intro b hb
    rw [mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hb), map_zero]

variable [Algebra A E]

/-- Denominators of invariants in each finite submodule can be cleared uniformly. -/
def Conducts (A E : Type) [CommRing A] [Field E] [Algebra A E] : Prop :=
  ∀ M : Submodule A E, M.FG →
    ∃ d : A, algebraMap A E d ≠ 0 ∧
    ∀ x ∈ M, (∀ τ : E ≃ₐ[A] E, τ x = x) →
      ∃ a, algebraMap A E a = algebraMap A E d * x

private lemma conducts_of_galois (I : Ideal A) [I.IsPrime] (K : Type) [Field K]
    [Algebra (A ⧸ I) K] [IsFractionRing (A ⧸ I) K]
    [Algebra A K] [IsScalarTower A (A ⧸ I) K]
    [Algebra K E] [IsGalois K E] [IsScalarTower A K E] : Conducts A E := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  rintro M ⟨s, rfl⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (A ⧸ I)) s g
  obtain ⟨b, eb⟩ := Ideal.Quotient.mk_surjective (d : A ⧸ I)
  have hb : algebraMap A K b = algebraMap (A ⧸ I) K d :=
    (IsScalarTower.algebraMap_apply A (A ⧸ I) K b).trans (congrArg _ eb)
  refine ⟨b, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply A K E, hb]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
      (nonZeroDivisors.ne_zero d.2))

  let g' := b • g.restrictScalars A
  have sub : Submodule.span A (s : Set E) ≤
      (LinearMap.range (Algebra.linearMap A K)).comap g' := by
    rw [Submodule.span_le]
    intro i hi
    obtain ⟨a, ha⟩ := hd i hi
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a, ?_⟩
    change algebraMap A K a = b • g i
    rw [Algebra.smul_def, hb, IsScalarTower.algebraMap_apply A (A ⧸ I)]
    exact ha.trans (Algebra.smul_def ..)
  intro x hx hv
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr
    (fun τ ↦ hv (τ.restrictScalars A))
  obtain ⟨a, e⟩ := sub hx
  change algebraMap A K a = b • g (algebraMap K E y) at e
  have : g (algebraMap K E y) = y := LinearMap.congr_fun hg y
  rw [this, Algebra.smul_def] at e
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply A K E, e, map_mul, ← IsScalarTower.algebraMap_apply]

variable (p : ℕ) [Fact p.Prime] [ZeroCast A p] [PerfectRing A p]

include p in
/-- Pass to a geometric point over a prime ideal. -/
lemma geometric (I : Ideal A) [I.IsPrime] {P : Prop}
    (h : ∀ (E : Type) [Field E] [Algebra A E] [IsAlgClosed E],
      ker (algebraMap A E) = I → Conducts A E → P) : P := by
  let K := FractionRing (A ⧸ I)
  have : ZeroCast K p := .algebra A K p
  have : CharP K p := ZeroCast.charP ..
  have : PerfectRing K p := by
    have he (x : A ⧸ I) : ∃ y, y ^ p = x := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := (pfrobEquiv A p).surjective x
      exact ⟨_, (map_pow _ y p).symm⟩
    refine PerfectRing.ofSurjective K p (fun x ↦ ?_)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) x
    obtain ⟨a, rfl⟩ := he a
    obtain ⟨b, rfl⟩ := he b
    rw [map_pow, map_pow, ← div_pow]
    exact ⟨_, rfl⟩
  have := PerfectRing.toPerfectField K p
  have : IsGalois K (AlgebraicClosure K) := ⟨⟩
  apply h (AlgebraicClosure K) _ (conducts_of_galois I K)
  rw [IsScalarTower.algebraMap_eq A K, ker_comp_of_injective _ (algebraMap K _).injective,
    IsScalarTower.algebraMap_eq A (A ⧸ I), ker_comp_of_injective _ (IsFractionRing.injective ..)]
  exact mk_ker

variable {p}

omit [PerfectRing A p] in
lemma Roof.finite (h : Roof p A B) : Finite (B →ₐ[A] E) := by
  have : ZeroCast E p := .algebra A E p
  have : CharP E p := ZeroCast.charP ..
  obtain ⟨s, hs⟩ := h.generated
  let D := Algebra.adjoin A (s : Set B)
  have : Module.Finite A D :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun _ _ ↦ h.integral.1 _
  refine Finite.of_injective (fun g ↦ g.comp D.val) ?_
  intro f g e
  ext b
  obtain ⟨k, hk⟩ := hs b
  have eq : f (b ^ p ^ k) = g (b ^ p ^ k) := DFunLike.congr_fun e (⟨_, hk⟩ : D)
  rw [map_pow, map_pow] at eq
  exact iterateFrobenius_inj E p k eq

omit [Fact p.Prime] [ZeroCast A p] [PerfectRing A p] in
lemma Roof.nonempty [IsAlgClosed E] (h : Roof p A B) : Nonempty (B →ₐ[A] E) := by
  have := h.integral
  obtain ⟨u, e, -⟩ := lift_geo (algebraMap A E) (⊥ : Ideal B)
    (by
      intro a ha
      have : a = 0 := h.injective ((show algebraMap A B a = 0 from ha).trans (map_zero _).symm)
      exact this ▸ Ideal.zero_mem _)
  exact ⟨⟨u, DFunLike.congr_fun e⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
