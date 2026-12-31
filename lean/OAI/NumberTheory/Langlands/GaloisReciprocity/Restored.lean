module

public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.MotionRational
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic

import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.URep.Pullback
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.Displacement
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Simultaneity even at a level

Given finitely many rows over the rational arithmetic and good primes
for these rows, we can realize them on one common level of that
arithmetic, with *all* those primes retained on the level.
In particular for `thm : g-rational`, apply to the rows of `ForwardSpec`
from the simultaneous conclusion of `CoreOn`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {I : Type} [Fintype I]

local notation "e" => ClosureHom.id ℚ

def absoluteLevel (q : LieQuotient K) : ZF K e →ₜ* q.G :=
  q.proj.comp ((KF.subtype K e).comp (.snd ..))

private def abCompact : ZF K e →ₜ* K :=
  (KF.subtype K e).comp (.snd ..)

private lemma model (R : Param (ZF K e)) (h : R.TimeTrivial) :
    ∃ X : URep K, ∀ z, R.char z = X.char z.2 := by
  let f : K →ₜ* ZF K e := (ContinuousMonoidHom.inr ..).comp (KF.rational K e).symm
  obtain ⟨X, hx⟩ := Param.unitary_of_compact (R.comp f)
  refine ⟨X, fun z => (h z.1 z.2).trans ?_⟩
  rw [← X.char_rep, ← hx.char, Param.char_rep]
  rfl

private lemma model_ker {R : Param (ZF K e)} {X : URep K}
    (h : ∀ z, R.char z = X.char z.2) (k : KF K e) :
    R.rep.ρ (1, k) = 1 ↔ X.ρ k = 1 := by
  have hr : R = (X.comp abCompact).toParam :=
    Param.ext ((funext h).trans (URep.char_toParam (X.comp abCompact)).symm)
  change (1, k) ∈ R.ker ↔ _
  rw [hr, Param.ker_eq_of_iso _ _ (URep.rep_toParam _)]
  change X.act k = 1 ↔ _
  rw [URep.act_apply]
  change Matrix.toLpLinAlgEquiv 2 (X.ρ _) = _ ↔ _
  rw [map_eq_one_iff _ (Matrix.toLpLinAlgEquiv 2).injective]

private lemma oneLevel [Stabilizers K]
    (R : I → Param (ZF K e)) (h : ∀ i, (R i).TimeTrivial) :
    ∃ (q : LieQuotient K) (A : I → Param q.G),
      (∀ i, R i = (A i).comp (absoluteLevel q)) ∧
      ∀ p, goodPrime K p {k | q.proj k = 1} ↔ ∀ i, (R i).GoodAt p := by
  choose X hX using fun i => model (R i) (h i)
  let s i := (X i).lieQuotient
  let q := Finset.univ.sup s
  have hs (i : I) : s i ≤ q := Finset.le_sup (f := s) (Finset.mem_univ i)
  refine ⟨q, fun i => ((X i).onQuotient (hs i)).toParam, fun i => Param.ext (funext fun z => ?_), fun p => ?_⟩
  · change (R i).char z = ((X i).onQuotient (hs i)).toParam.char (q.proj z.2)
    rw [hX, URep.char_toParam]
    unfold URep.char
    rw [URep.onQuotient_proj]
    rfl
  have hk (k : KF K e) : q.proj k = 1 ↔ ∀ i, (R i).rep.ρ (1, k) = 1 := by
    have aux (a : Finset I) : (k : K) ∈ (a.sup s).kernel ↔ ∀ i ∈ a, (R i).rep.ρ (1, k) = 1 := by
      classical
      induction a using Finset.induction_on with
      | empty => simp
      | @insert i a _ ih =>
        rw [Finset.sup_insert, LieQuotient.kernel_sup, Subgroup.mem_inf, ih,
          Finset.forall_mem_insert, model_ker (hX i)]
        simp [s]
    rw [LieQuotient.proj_eq_one]
    simpa only [Finset.mem_univ, true_implies] using aux Finset.univ
  rw [goodPrime_iff]
  exact ⟨fun g i x hx k hk' => (hk _).mp (g x hx k hk') i,
    fun g x hx k hk' => (hk _).mpr fun i => g i x hx k hk'⟩

open FundamentalCurve

theorem simultaneous_level [HaveRestoration] {B : Base} [B.Valid]
    (T : Tower B) [T.Valid] (R : I → Param (ZF T.K e))
    (ht : ∀ i, (R i).TimeTrivial) :
    ∃ (q : LieQuotient T.K) (A : I → Param q.G),
      (∀ i, R i = (A i).comp (absoluteLevel q)) ∧
      (T.restored q).IsLevel ∧ T.Proj (T.restored q) (TimeGroup.map q.proj) ∧
      (T.restored q).retained ∈ Filter.cofinite ∧
      (∀ p, p ∈ (T.restored q).retained ↔ ∀ i, (R i).GoodAt (FinPlace.ratEquiv.symm p)) ∧
      ∀ p ∈ (T.restored q).retained, ∀ x,
        ∃ z ∈ frobs T.K e (FinPlace.ratEquiv.symm p),
          absoluteLevel q z = (T.restored q).h p x ∧
          ∀ i, (R i).roots z = (A i).roots ((T.restored q).h p x) := by
  obtain ⟨q, A, h, g⟩ := oneLevel R ht
  refine ⟨q, A, h, T.restored_isLevel q, T.proj_restored q, T.restored_retained_cofinite q,
    fun p => (T.mem_restored q p).trans (g _), fun p hp x => ?_⟩
  let v := FinPlace.ratEquiv.symm p
  let y := T.primePt p x
  have hv : y.rational = v := T.rational_primePt p x
  let z : ZF T.K e := (Multiplicative.ofAdd (Real.log v.q), (KF.rational T.K e).symm y.displacement)
  rw [T.restored_h q hp x]
  refine ⟨z, ⟨rfl, y, hv, ?_⟩, rfl, fun i => ?_⟩
  · have hm := y.displacement_mem
    rw [hv, Place.finite_period] at hm
    exact hm
  · rw [h, Param.roots_comp]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity
