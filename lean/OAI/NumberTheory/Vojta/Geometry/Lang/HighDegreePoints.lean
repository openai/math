module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.EssentialFiniteness
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.NoetherNormalization

/-!
# Closed points of high degree

Any nonempty open of our curve has closed points of arbitrarily high degree. We
use Noether normalization on an affine and lift high-degree points of
the line (or higher affine space).
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {k : Type} [Field k]

/-! Finite extensions of arbitrarily high degree -/

open Polynomial in
private lemma not_finite (K : Type) [Field K] [Algebra ℚ K] (hc : IsAlgClosure ℚ K)
    (h : FiniteDimensional ℚ K) : False := by
  have := hc.isAlgClosed
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Module.finrank ℚ K + 2)
  have hi := cyclotomic.irreducible_rat hp'.pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K _ (degree_pos_of_irreducible hi).ne'
  have le := minpoly.natDegree_le (A := ℚ) x
  rw [← minpoly.eq_of_irreducible_of_monic hi hx (cyclotomic.monic ..),
    natDegree_cyclotomic, Nat.totient_prime hp'] at le
  omega

private lemma not_closed (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (h : Algebra.EssFiniteType ℚ K) : False :=
  @not_finite (algebraicClosure ℚ K) _ (_) (algebraicClosure.isAlgClosure ..)
    (IntermediateField.finite_algebraicClosure ..)

variable (k) [CharZero k] [Algebra.EssFiniteType ℤ k]

open IntermediateField in
private lemma high_field (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K),
      n ≤ Module.finrank k K := by
  let Ω := AlgebraicClosure k
  -- Else Ω would be finitely generated over ℚ.
  have h : Cardinal.aleph0 ≤ Module.rank k Ω := by
    by_contra! h
    have := Module.rank_lt_aleph0_iff.mp h
    have := Algebra.EssFiniteType.of_comp ℤ ℚ k
    exact not_closed Ω (Algebra.EssFiniteType.comp ℚ k Ω)
  obtain ⟨x, hx⟩ :=
    exists_linearIndependent_of_le_rank (n := n) (Cardinal.natCast_lt_aleph0.le.trans h)
  let K := adjoin k (Set.range x)
  have : FiniteDimensional k K := finiteDimensional_adjoin fun _ _ =>
    Algebra.IsIntegral.isIntegral _
  refine ⟨K, inferInstance, inferInstance, this, ?_⟩
  have h : LinearIndependent k (fun i => (⟨x i, subset_adjoin _ _ (Set.mem_range_self _)⟩ : K)) :=
    .of_comp K.val.toLinearMap hx
  simpa using h.fintype_card_le_finrank

/-! Closed points -/

-- Lift one closed point under a finite surjective map of affines.
omit [CharZero k] [Algebra.EssFiniteType ℤ k] in
private lemma high_lift (S R : Type) [CommRing S] [Algebra k S] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R]
    (a : S →ₐ[k] R) (ha : Function.Injective a) (hi : a.toRingHom.Finite)
    (K : Type) [Field K] [Algebra k K] (b : S →ₐ[k] K) (hb : Function.Surjective b) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (f : R →ₐ[k] L), Function.Surjective f ∧ Module.finrank k K ≤ Module.finrank k L := by
  let := a.toRingHom.toAlgebra
  have : Module.Finite S R := RingHom.finite_algebraMap.mp hi
  have := RingHom.ker_isMaximal_of_surjective b hb
  obtain ⟨Q, _, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := R) (RingHom.ker b) (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap S R)).mp ha]; exact bot_le)
  let := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ Q)
  let e := b.liftOfSurjective hb ((Ideal.Quotient.mkₐ k Q).comp a) (by
    intro x hx
    change (Ideal.Quotient.mk Q) (a x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.ge hx))
  exact ⟨_, _, _, this, _, Ideal.Quotient.mkₐ_surjective k Q,
    LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective⟩

open MvPolynomial in
private lemma high_affine (R : Type) [CommRing R] [Nontrivial R]
    [Algebra k R] [Algebra.FiniteType k R] (hr : ¬ Module.Finite k R) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (f : R →ₐ[k] L), Function.Surjective f ∧ n ≤ Module.finrank k L := by
  obtain ⟨K, _, _, _, hc⟩ := high_field k n
  -- Normalize (Noether) onto affine space (dimension > 0).
  obtain ⟨s, a, ha, hi⟩ := exists_finite_inj_algHom_of_fg k R
  have : Nonempty (Fin s) := by
    by_contra! he
    have : (algebraMap k (MvPolynomial (Fin s) k)).Finite :=
      RingHom.Finite.of_surjective _ (isEmptyAlgEquiv k _).symm.surjective
    apply hr
    apply RingHom.finite_algebraMap.mp
    rw [← a.comp_algebraMap]
    exact RingHom.Finite.comp hi this
  -- Use a primitive element to make Spec K a closed point there, then lift.
  let b := Field.powerBasisOfFiniteOfSeparable k K
  have hs : Function.Surjective (aeval (R := k) fun _ : Fin s => b.gen) := by
    rw [← AlgHom.range_eq_top, aeval_range, Set.range_const]
    exact b.adjoin_gen_eq_top
  obtain ⟨_, _, _, h, _, hf, le⟩ := high_lift k _ R a ha hi K _ hs
  exact ⟨_, _, _, h, _, hf, hc.trans le⟩

variable {k}

/-- In a nonempty open of a nontrivial irreducible variety one can find
closed points of arbitrarily high degree. -/
public lemma high_point {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (c : X ⟶ Sp k) [LocallyOfFiniteType c] [IsSeparated c]
    (U : X.Opens) (hU : genericPoint X ∈ U) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (s : Sp L ⟶ U.toScheme),
      IsClosedImmersion (s ≫ U.ι) ∧ (s ≫ U.ι) ≫ c = Sp.map (algebraMap k L) ∧
      n ≤ Module.finrank k L := by
  obtain ⟨V, aff, hV, hle⟩ := exists_isAffineOpen_mem_and_subset hU
  have le : V ≤ U := hle
  have : IsAffine V.toScheme := aff
  let R : Type := Γ(V.toScheme, ⊤)
  let j : Sp R ⟶ U.toScheme := V.toScheme.isoSpec.inv ≫ X.homOfLE le
  let i := j ≫ U.ι
  let := (Spec.preimage (i ≫ c)).hom.toAlgebra
  have e : Sp.map (algebraMap k R) = i ≫ c := Spec.map_preimage _
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      (show LocallyOfFiniteType (Sp.map (algebraMap k R)) from e.symm ▸ inferInstance))
  have : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨⟨_, hV⟩, trivial⟩⟩
  have : Nontrivial R := inferInstanceAs (Nontrivial Γ(V.toScheme, ⊤))
  -- If our affine open were finite then X would have dimension zero.
  have hr : ¬ Module.Finite k R := by
    intro h
    have : IsFinite (i ≫ c) := e ▸
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr h)
    have := IsProper.of_comp i c
    have : IsDominant i :=
      ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    have := surjective_of_isDominant_of_isClosed_range i i.isClosedMap.isClosed_range
    have := IsLocallyArtinian.of_locallyQuasiFinite (i ≫ c)
    have (x : X) : IsClosed {x} := by
      obtain ⟨y, rfl⟩ := i.surjective x
      rw [← Set.image_singleton]
      exact i.isClosedMap _ isClosed_singleton
    have : T1Space X := ⟨this⟩
    obtain ⟨x, y, hne⟩ := exists_pair_ne X
    exact hne ((genericPoint_specializes x).eq.symm.trans (genericPoint_specializes y).eq)
  obtain ⟨L, _, _, _, f, hf, hn⟩ := high_affine k R hr n
  -- The point stays closed in X.
  let s := Sp.map f.toRingHom
  refine ⟨L, _, _, ‹_›, s ≫ j, ?_⟩
  rw [Category.assoc]
  have w : (s ≫ i) ≫ c = Sp.map (algebraMap k L) := by
    rw [Category.assoc, ← e, ← Sp.map_comp]
    exact congrArg Sp.map f.comp_algebraMap
  have : IsFinite ((s ≫ i) ≫ c) := w.symm ▸
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹_›)
  have := IsProper.of_comp (s ≫ i) c
  have : IsClosedImmersion s := .spec_of_surjective _ hf
  exact ⟨.of_isPreimmersion _ (s ≫ i).isClosedMap.isClosed_range, w, hn⟩

end OAI.NumberTheory.Vojta.Geometry.Lang
