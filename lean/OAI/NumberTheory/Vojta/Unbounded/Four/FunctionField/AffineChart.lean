module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree
public import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Affine charts

Take the normalization of the affine line in the function field,
using Mathlib's function field and integral closure theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open Polynomial Module
open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

/-- Some desired properties of an affine chart (additional
hypotheses such as Dedekind are generally used with this). -/
structure Chart (x : F) (A : Subalgebra K F) : Prop where
  mem : x ∈ A
  not_field : ¬ IsField A
  integral {S : Subalgebra K F} : x ∈ S → ∀ {y}, y ∈ A → IsIntegral S y

variable {x : F} {A : Subalgebra K F}

theorem Chart.le_O (ha : Chart x A) {P : Place F} (hx : P.Reg x) : A ≤ P.O :=
  fun _ h => P.reg_of_isIntegral le_rfl (ha.integral hx h)

theorem Chart.le_val (ha : Chart x A) {V : ValuationSubring F}
    (h : ∀ a : K, algebraMap K F a ∈ V) (hx : x ∈ V) : A.toSubring ≤ V.toSubring := by
  let S : Subalgebra K F := { V.toSubring with algebraMap_mem' := h }
  intro y hy
  have hy' : IsIntegral V y := ha.integral (S := S) hx hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property

private theorem int_transfer {S : Subalgebra K F} (hx : x ∈ S) {y}
    (hy : (aeval (R := K) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (aeval (R := K) x).codRestrict S fun _ =>
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (aeval_mem_adjoin_singleton K x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy

private theorem rat_alg [IsCurve F] (hx : Nonconstant x)
    [Algebra K[X] F]
    (h : ∀ p : K[X], algebraMap K[X] F p = aeval x p) :
    ∃ _ : Algebra (RatFunc K) F,
      IsScalarTower K[X] (RatFunc K) F ∧ FunctionField K F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F := by
  let e := RatFunc.algEquivOfTranscendental x hx.transcendental
  let f := K⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have he : finrank (RatFunc K) F = finrank K⟮x⟯ F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
  have hfin : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr hx.finite)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin, he⟩
  intro p
  rw [h]
  change _ = K⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

theorem chart_full [IsCurve F] (hx : Nonconstant x) :
    ∃ (_ : Algebra K[X] F) (_ : Algebra (RatFunc K) F),
      IsScalarTower K[X] (RatFunc K) F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F ∧
      ∃ (A : Subalgebra K F) (_ : Algebra K[X] A),
        IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A ∧
        IsScalarTower K[X] A F ∧ IsScalarTower K K[X] A ∧ Module.Finite K[X] A ∧
        (algebraMap K[X] A X : F) = x := by
  let := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsScalarTower K K[X] F :=
    .of_algebraMap_eq fun _ => ((aeval x).commutes _).symm
  obtain ⟨_, tw, hfin, he⟩ := rat_alg hx (fun _ => rfl)
  refine ⟨_, _, tw, he, ?_⟩
  let B := FunctionField.ringOfIntegers K F
  let A := B.restrictScalars K
  let alg := (inferInstance : Algebra K[X] B)
  let : Algebra K[X] A := alg
  have hb : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) F B
  have ht : Algebra.FiniteType K B := .trans (S := K[X]) inferInstance inferInstance
  have ex : (algebraMap K[X] A X : F) = x := aeval_X x
  have ha : Chart x A := by
    refine ⟨?_, FunctionField.ringOfIntegers.not_isField K F, fun hs _ hy => int_transfer hs hy⟩
    exact ex ▸ (algebraMap K[X] A X).property
  exact ⟨A, _, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, ha, (inferInstance : IsScalarTower K[X] B F), (inferInstance : IsScalarTower K K[X] B),
    hb, ex⟩

theorem chart [IsCurve F] (hx : Nonconstant x) :
    ∃ A : Subalgebra K F,
      IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A := by
  obtain ⟨_, _, _, _, A, _, hd, hf, ht, ha, _⟩ := chart_full hx
  exact ⟨A, hd, hf, ht, ha⟩

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
