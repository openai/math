/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The copied Mathlib source carries the following attribution:
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
module

public import OAI.NumberTheory.ShaFiniteness
public import OAI.NumberTheory.ShaCohomology
public import Mathlib.Order.CompletePartialOrder
import all OAI.NumberTheory.ShaFiniteness.Statement
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section
noncomputable section

namespace WeierstrassCurve.Affine

open IsDedekindDomain _root_.NumberField

variable {K : Type*} [Field K] (W : Affine K)

-- Pin the names of these instances so the action is independent of the module name.
local instance instTopologicalSpacePointAlgebraicClosureBaseChange_comparatorChallenges :
    TopologicalSpace (W⁄(AlgebraicClosure K)).Point := ⊥
local instance instDiscreteTopologyPointAlgebraicClosureBaseChange_comparatorChallenges :
    DiscreteTopology (W⁄(AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- The natural Galois action on the geometric points with their discrete topology. -/
noncomputable def galoisRepresentation : TopRep ℤ <| Field.absoluteGaloisGroup K := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by ext P; cases P <;> rfl
    map_mul' σ τ := by ext P; cases P <;> rfl }

/-- The subgroup of the first continuous Galois cohomology group consisting of classes
whose restrictions vanish at every infinite and finite place. -/
noncomputable def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1

namespace Rat

open CategoryTheory OAI.NumberTheory.ShaCohomology OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness.Galois

open scoped Classical

variable (E : Affine ℚ)

local instance : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩

private def crossedRep (x : E.tateShafarevich) : cocycles E ℚ Qbar :=
  ⟨fun g => eval (rep x.val) g,
    (IsLocallyConstant.iff_continuous (eval (rep x.val))).2 (eval (rep x.val)).continuous,
    fun g h => crossed (rep x.val) g h⟩

private lemma vanishes (x : E.tateShafarevich) {L : Type} [Field L] [Algebra ℚ L]
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L))
      (𝟙 _) (X := E.galoisRepresentation) 1).hom x.val = 0)
    {M : Type} [Field M] [CharZero M] (b : L →+* M) :
    res E M (embedding M) (QuotientAddGroup.mk (crossedRep E x)) = 0 := by
  obtain ⟨P, hp⟩ := local_coboundary x.val (algebraMap ℚ L) hx b (embedding M).toRingHom
    (fun u => DFunLike.congr_fun (Subsingleton.elim
      ((embedding M).toRingHom.comp (algebraMap ℚ Qbar))
      ((algebraMap M (AlgebraicClosure M)).comp (b.comp (algebraMap ℚ L)))) u)
    (resG M (embedding M)) (resG_spec M (embedding M))
  let Q : Points E Qbar := P
  change (QuotientAddGroup.mk (resZ E M (embedding M) (crossedRep E x)) : LocalH1 E M) = 0
  apply (QuotientAddGroup.eq_zero_iff _).2
  refine ⟨incl E (embedding M) Q, ?_⟩
  rw [← resZ_coboundary]
  apply Subtype.ext
  funext g
  exact congrArg (incl E (embedding M)) (hp g).symm

private def toSha (x : E.tateShafarevich) : Sha E := by
  refine ⟨QuotientAddGroup.mk (crossedRep E x), ?_⟩
  rw [Sha, AddMonoidHom.mem_ker]
  apply Prod.ext
  · let v : InfinitePlace ℚ := default
    exact vanishes E x (L := v.Completion) (AddSubgroup.mem_iInf.mp x.property.1 v)
      (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)).toRingHom
  · funext p
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
    exact vanishes E x (L := v.adicCompletion ℚ) (AddSubgroup.mem_iInf.mp x.property.2 v)
      (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv.toRingHom

/-- Finiteness of Sha for rational elliptic curves in continuous cohomology. -/
theorem finite_tateShafarevich (E : Affine ℚ) [E.IsElliptic] : Finite E.tateShafarevich := by
  have := OAI.NumberTheory.ShaFiniteness.main E inferInstance
  apply Finite.of_injective (toSha E)
  intro x y h
  have hz : (QuotientAddGroup.mk (crossedRep E x) : H1 E ℚ Qbar) =
      QuotientAddGroup.mk (crossedRep E y) := congrArg Subtype.val h
  obtain ⟨P, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hz
  apply Subtype.ext
  exact eq_of_sub P fun g => congrArg (fun z : cocycles E ℚ Qbar => z.val g) hp.symm

end Rat

end WeierstrassCurve.Affine
