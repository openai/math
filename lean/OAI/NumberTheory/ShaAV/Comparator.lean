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

public import OAI.NumberTheory.ShaAV.Finiteness
public import OAI.NumberTheory.ShaCohomology
public import Mathlib.Order.CompletePartialOrder
import OAI.NumberTheory.ShaAV.Statement.Restrict

@[expose] public section
noncomputable section

namespace SAV.AbVar

open OAI.NumberTheory.ShaCohomology CategoryTheory

variable {k : Type} [Field k] (A : AbVar k)

local instance : TopologicalSpace (A.Point (AlgebraicClosure k)) := ⊥
local instance : DiscreteTopology (A.Point (AlgebraicClosure k)) := ⟨rfl⟩

open AlgebraicGeometry in
/-- The natural Galois action on the geometric points with their discrete topology. -/
def galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup k) := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (A.map σ.toAlgHom).toIntLinearMap }
    map_one' := by
      ext P
      have h : specMap (AlgHom.id k (AlgebraicClosure k)) = 𝟙 _ :=
        (algSpec (.of k)).map_id (.op (CommAlgCat.of k (AlgebraicClosure k)))
      change specMap (AlgHom.id k (AlgebraicClosure k)) ≫ Additive.toMul P = Additive.toMul P
      rw [h, Category.id_comp]
    map_mul' σ τ := by
      ext P
      have h : specMap (σ.toAlgHom.comp τ.toAlgHom) =
          specMap σ.toAlgHom ≫ specMap τ.toAlgHom :=
        (algSpec (.of k)).map_comp (CommAlgCat.ofHom σ.toAlgHom).op (CommAlgCat.ofHom τ.toAlgHom).op
      change specMap (σ.toAlgHom.comp τ.toAlgHom) ≫ Additive.toMul P = _
      rw [h, Category.assoc]
      rfl }

open IsDedekindDomain NumberField

/-- The subgroup of the first continuous Galois cohomology group consisting of classes
whose restrictions vanish at every infinite and finite place. -/
def tateShafarevich [NumberField k] :
    AddSubgroup <| continuousCohomology 1 A.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace k ↦ v.Completion) A.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 k ↦ v.adicCompletion k) A.galoisRepresentation 1

variable [NumberField k]

local instance : DiscreteTopology A.galoisRepresentation := ⟨rfl⟩

private def crossedRep (x : A.tateShafarevich) : A.Z k :=
  ⟨fun g => eval (rep x.val) g,
    (IsLocallyConstant.iff_continuous (eval (rep x.val))).2 (eval (rep x.val)).continuous,
    fun g h => crossed (rep x.val) g h⟩

private lemma mem_sha (x : A.tateShafarevich) :
    A.mkClass k (A.crossedRep x) ∈ A.Sha k := by
  rw [mkClass_mem_Sha_iff]
  intro v
  have hx : (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap k v.Completion))
      (𝟙 _) (X := A.galoisRepresentation) 1).hom x.val = 0 := by
    cases v with
    | infinite w => exact AddSubgroup.mem_iInf.mp x.property.1 w
    | finite w => exact AddSubgroup.mem_iInf.mp x.property.2 w
  let f := v.lift k
  obtain ⟨P, hp⟩ := local_coboundary x.val (algebraMap k v.Completion) hx
    (RingHom.id _) f.top.toRingHom f.comm f.res f.res_spec
  let Q : A.Point (AlgebraicClosure k) := P
  refine ⟨A.map f.top Q, ?_⟩
  apply Subtype.ext
  funext g
  rw [d_apply, resZ_apply, ← A.map_act f g Q, ← map_sub]
  exact congrArg (A.map f.top) (hp g).symm

private def toSha (x : A.tateShafarevich) : A.Sha k :=
  ⟨A.mkClass k (A.crossedRep x), A.mem_sha x⟩

/-- Finiteness of the Tate–Shafarevich group of an abelian variety over a number field. -/
theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) :
    Finite A.tateShafarevich := by
  have := SAV.main k A
  apply Finite.of_injective A.toSha
  intro x y h
  have hz : A.mkClass k (A.crossedRep x - A.crossedRep y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  obtain ⟨P, hp⟩ := (A.mkClass_eq_zero _).mp hz
  apply Subtype.ext
  exact eq_of_sub P fun g => congrArg (fun z : A.Z k => z.val g) hp.symm

end SAV.AbVar
