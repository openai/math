module

public import OAI.NumberTheory.Transcendence.Eff.FP
public import OAI.NumberTheory.Transcendence.Eff.Cx
import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC

/-! # Cohomology algorithms

* Over a PID, for finite free terms: get FP data.
* Over a field, we can always extract a basis from FP data.
* (See `FPInt` for extraction over ℤ.)
* With finite terms, simply compute the whole cohomology group by
  enumeration.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective.FP
open CxEff
open Module

lemma surj :
    Can (ALL (R : Type) [CommRing R] [ERep R], enumRing R ⟶ₑ PM R M, RM R N,
      INPUT f : M →ₗ[R] N, ALL _ : Function.Surjective f,
      getE (LinearMap.ker f) ⟶ₑ
      (INPUT y, FIND x, f x = y) ⟶ₑ data R N) := by
  eff_intro' R M N f hf +_ +pre
  let e := f.quotKerEquivOfSurjective hf
  have app (x : M) : e ((LinearMap.ker f).mkQ x) = f x := rfl
  eff_apply of_equiv _ _ _ e
  · eff [quot]
  eff_split
  · eff_intro (x,h)
    eff_obtain y hy := h
    rw [← hy]
    eff_change getE (f y)
    eff
  · eff_intro y
    eff_obtain x hx := pre y
    · eff
    dsimp only
    rw [← hx, ← app, LinearEquiv.symm_apply_apply]
    eff

private lemma dLinear :
    Can (ECX X, ALL (R : Type) [CommRing R] [X.Scalar R],
      INPUT i j, ALL h : i+1=j,
      getE (X.dLinear R h) ∧ₑ getE (X.dCycle R h)) := by
  eff_intro' X R i j h
  eff_split <;> eff_change getE (X.d h) <;> eff

lemma cohomology :
    Can (ALL (R : Type) [CommRing R] [ERep R] [IsDomain R] [IsPrincipalIdealRing R],
      enumRing R ⟶ₑ decEqE R ⟶ₑ
      ALL (X : Cx.{0}) [X.Scalar R] [∀ i, ERep (X.E i)],
      cxOps X ⟶ₑ
      (INPUT i, moduleOps R (X.E i) ∧ₑ basisData R (X.E i)) ⟶ₑ
      INPUT i, data R (X.H i)) := by
  eff_intro' R X i
  eff_apply surj R _ _ (X.clLinear R i) (X.clLinear_surjective R i)
  · eff
  · unfold Cx.cycleSub
    eff_basis n b : R, X.E i
    eff_basis n' b' : R, X.E (i+1)
    have := Module.Free.of_basis b
    have := Module.Free.of_basis b'
    eff_apply kernel <;> eff [free, dLinear]
  · eff_intro x
    eff_change getE (X.cl x.val)
    have : X.Cycle x.val := x.property
    eff
  · have eq : LinearMap.ker (X.clLinear R i) =
        LinearMap.range (X.dCycle R (sub_add_cancel i 1)) := by
      ext x
      exact X.exact_dCycle_cl R _ x
    rw [eq]
    eff [dLinear]
  · eff_intro (a,ha)
    eff_obtain x hx := ha
    eff_use ⟨x,hx.1⟩
    · eff
    · exact hx.2

lemma over_field :
    Can (ALL (K : Type) [Field K] [ERep K], enumField K ⟶ₑ
      PM K M, vectorData K M ∧ₑ enumerate M) := by
  eff_intro' K M +h
  eff_split
  · eff_apply Vector.vector_of_basis
    · eff
    · eff
    · eff
    have := finite K M h.can
    eff_obtain p := search K M ℕ (fun n => Fin n → K)
      ⟨_, ⟨(finBasis K M).equivFun.symm⟩⟩
    · eff
    · eff
    · eff_intro n
      eff_apply free <;> eff
    eff_apply Vector.data_equiv _ _ _ p.2 <;> eff
  · eff

lemma finite_cohomology :
    Can (ECX X, (INPUT i, finData (X.E i)) ⟶ₑ INPUT i, finData (X.H i)) := by
  eff_intro' X i
  eff_have : decEqE (X.H i)
  · eff_apply decEq_H
    · eff
    · unfold Cx.Bdry
      eff
  eff_have : listAll (X.H i)
  · eff_apply can_listAll_surj _ _ (X.cyclesCl i)
    · intro a
      obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
      exact ⟨⟨x,hx⟩,X.cyclesCl_apply _⟩
    · eff_change listAll {x : X.E i // X.Cycle x}
      eff
    · eff
  eff

end OAI.NumberTheory.Transcendence.Effective.FP
