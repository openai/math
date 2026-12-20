module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.Cardinality

/-!
# Generic motion

A generic finite list of complex parameters can be varied freely by derivations
over given countably many constants. We construct the derivations on an
algebraically independent family generating up to algebraic extension.
-/

namespace SAV.Polar

open MvPolynomial KaehlerDifferential Cardinal

variable {K L I : Type} [Field K] [Field L]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The polynomial algebra on a transcendence basis maps formally étale
into a characteristic zero extension. -/
lemma formallyEtale_of_basis [CharZero L] [Algebra K L] {a : I → L}
    (ha : IsTranscendenceBasis K a) :
    (aeval (R := K) a).toRingHom.FormallyEtale := by
  let S := Set.range a
  let A := Algebra.adjoin K S
  let F := IntermediateField.adjoin K S
  letI : Algebra.IsAlgebraic F L := ha.isAlgebraic_field
  haveI : Algebra.FormallyEtale A F :=
    .of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale F L :=
    .of_isSeparable F L
  have hor : (algebraMap A L).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (.comp _ F _)
  let e := ha.1.aevalEquiv
  have he : e.toAlgHom.toRingHom.FormallyEtale := by
    letI := e.toAlgHom.toRingHom.toAlgebra
    change Algebra.FormallyEtale (MvPolynomial I K) A
    exact Algebra.FormallyEtale.of_equiv (A := MvPolynomial I K)
      { e with commutes' := fun _ => rfl }
  exact he.comp hor

lemma exists_motion_of_basis [CharZero L] [Algebra K L] {a : I → L}
    (ha : IsTranscendenceBasis K a) (v : I → L) :
    ∃ δ : Derivation K L L, (∀ i, δ (a i) = v i) := by
  let P := MvPolynomial I K
  letI : Algebra P L := (aeval (R := K) a).toRingHom.toAlgebra
  haveI : IsScalarTower K P L :=
    .of_algebraMap_eq fun x => ((aeval (R := K) a).commutes x).symm
  haveI : Algebra.FormallyEtale P L := formallyEtale_of_basis ha
  let base : Derivation K P L := mkDerivation K v
  let lift : Ω[L⁄K] →ₗ[L] L :=
    (base.liftKaehlerDifferential.liftBaseChange L).comp
      (tensorKaehlerEquivOfFormallyEtale K P L).symm.toLinearMap
  refine ⟨lift.compDer (D K L), fun i => ?_⟩
  have hai : algebraMap P L (X i) = a i := aeval_X (R := K) a i
  change lift ((D K L) (a i)) = _
  rw [← hai]
  simp [lift, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, base]
  exact mkDerivation_X ..

/-- Parameters with arbitrary first-order motion over the constants. -/
public theorem exists_parameters (ι : Type) [Countable ι] {s : Set ℂ} (hs : s.Countable) :
    ∃ a : ι → ℂ, ∀ b : ι → ℂ, ∃ D : Derivation ℚ ℂ ℂ,
        (∀ x ∈ s, D x = 0) ∧ (∀ i, D (a i) = b i) := by
  let A := IntermediateField.adjoin ℚ s
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis A ℂ
  have ha : #A ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le ℚ s).trans <| max_le
      (max_le mk_le_aleph0 (mk_le_aleph0_iff.mpr hs)) le_rfl
  have hi : ℵ₀ < #T := by
    by_contra! h
    let r := Set.range (Subtype.val : T → ℂ)
    let E := IntermediateField.adjoin A r
    have hr : #r ≤ ℵ₀ := by simpa [r] using h
    have he : #E ≤ ℵ₀ :=
      (IntermediateField.cardinalMk_adjoin_le A r).trans <| max_le (max_le ha hr) le_rfl
    haveI : Algebra.IsAlgebraic E ℂ := ht.isAlgebraic_field
    have := (Algebra.IsAlgebraic.cardinalMk_le_max E ℂ).trans (max_le he le_rfl)
    exact (mk_complex.symm ▸ aleph0_lt_continuum).not_ge this
  obtain ⟨e⟩ : Nonempty (ι ↪ T) := (show #ι ≤ #T from mk_le_aleph0.trans hi.le)
  refine ⟨fun i => e i, fun b => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_motion_of_basis ht (Function.extend e b 0)
  refine ⟨δ.restrictScalars ℚ, fun x hx =>
    δ.map_algebraMap ⟨x, IntermediateField.subset_adjoin _ _ hx⟩,
    fun i => (hδ _).trans (e.injective.extend_apply _ _ _)⟩

variable {I : Type} [Fintype I]

private def Chain (δ : Derivation ℚ ℂ ℂ) (p : MvPolynomial I ℂ) : Prop :=
  ∀ x, δ (eval x p) = ∑ i, δ (x i) * eval x (pderiv i p)

private lemma chain_of_kills_constants' (p : MvPolynomial I ℂ) :
    ∃ t : Set ℂ, t.Finite ∧ ∀ δ : Derivation ℚ ℂ ℂ, (∀ z ∈ t, δ z = 0) → Chain δ p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨{a}, Set.finite_singleton _, fun δ h x => ?_⟩
      simp [h a rfl]
  | add p q hp hq =>
      obtain ⟨t, tf, hp⟩ := hp
      obtain ⟨s, sf, hq⟩ := hq
      refine ⟨t ∪ s, tf.union sf, fun δ h x => ?_⟩
      rw [map_add, map_add, hp δ (fun _ m => h _ (.inl m)),
        hq δ (fun _ m => h _ (.inr m)), ← Finset.sum_add_distrib]
      simp [mul_add]
  | mul_X p i hp =>
      obtain ⟨t, tf, hp⟩ := hp
      refine ⟨t, tf, fun δ h x => ?_⟩
      rw [map_mul, δ.leibniz, hp δ h]
      simp [pderiv_X, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ h
        simp [Pi.single_eq_of_ne (Ne.symm h)]
      · simp

/-- Finitely many constants suffice for differentiating the equations. -/
public lemma chain_of_kills_constants {S : Type} [Finite S] (p : S → MvPolynomial I ℂ) :
    ∃ t : Set ℂ, t.Finite ∧ ∀ δ : Derivation ℚ ℂ ℂ, (∀ z ∈ t, δ z = 0) →
      ∀ j x, δ (eval x (p j)) = ∑ i, δ (x i) * eval x (pderiv i (p j)) := by
  choose t tf ht using fun j => chain_of_kills_constants' (p j)
  exact ⟨⋃ i, t i, Set.finite_iUnion tf, fun δ h j =>
    ht j δ (fun _ m => h _ (Set.mem_iUnion.mpr ⟨j, m⟩))⟩

end SAV.Polar
