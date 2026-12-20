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

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory

universe u v

/-- Classes whose restriction to every local Galois group vanishes. -/
noncomputable def tateShafarevich {K : Type u} {V : Type v} [Field K]
    (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker

end ContinuousCohomology

/-! # Continuous H¹ and crossed homomorphisms

Evaluate a homogeneous cocycle at (1, σ). We only need the injection on H¹
and compatibility with restrictions to completions.
-/

noncomputable section

namespace OAI.NumberTheory.ShaCohomology

open CategoryTheory Limits TopRep ContinuousCohomology

section Complex

universe w

variable (C : CochainComplex (TopModuleCat.{w} ℤ) ℕ)

lemma injective_i : Function.Injective (C.iCycles 1).hom := by
  let a := C.cyclesIsKernel 1 2 (by simp)
  let b := TopModuleCat.isLimitKer (C.d 1 2)
  let e := a.conePointUniqueUpToIso b
  have h : e.hom ≫ TopModuleCat.kerι (C.d 1 2) = C.iCycles 1 :=
    a.conePointUniqueUpToIso_hom_comp b WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  rw [← h] at hxy
  exact hxy

lemma pi_properties :
    Function.Surjective (C.homologyπ 1).hom ∧
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _

end Complex

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  ((homogeneousCochains X).iCycles 1).hom z |>.val

def eval (z : cocycles X 1) : C(G, X) := cochain z 1

lemma translate (z : cocycles X 1) (g h : G) :
    X.ρ g (eval z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains X).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change X.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

lemma diff (z : cocycles X 1) (g h : G) :
    cochain z g h = eval z h - eval z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

lemma crossed (z : cocycles X 1) (g h : G) :
    eval z (g * h) = eval z g + X.ρ g (eval z h) := by
  rw [translate, diff, add_sub_cancel]

lemma zero_iff (z : cocycles X 1) :
    (π X 1).hom z = 0 ↔ ∃ P : X, ∀ g, eval z g = X.ρ g P - P := by
  let C := homogeneousCochains X
  rw [(pi_properties C).2]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change X.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply X 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, X) := eval z + ContinuousMap.const G P
    have hf (g : G) : f g = X.ρ g P := by
      change eval z g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change X.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply X 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = cochain z g h
    rw [diff]
    exact add_sub_add_right_eq_sub _ _ P

def rep (x : continuousCohomology 1 X) : cocycles X 1 :=
  ((pi_properties (homogeneousCochains X)).1 x).choose

lemma pi_rep (x : continuousCohomology 1 X) : (π X 1).hom (rep x) = x :=
  ((pi_properties (homogeneousCochains X)).1 x).choose_spec

lemma eq_of_sub {x y : continuousCohomology 1 X} (P : X)
    (h : ∀ g, eval (rep x) g - eval (rep y) g = X.ρ g P - P) : x = y := by
  have hh : (π X 1).hom (rep x - rep y) = 0 := by
    refine (zero_iff _).2 ⟨P, fun g => ?_⟩
    unfold eval cochain
    rw [map_sub]
    exact h g
  rwa [map_sub, pi_rep, pi_rep, sub_eq_zero] at hh

lemma local_zero (x : continuousCohomology 1 X) (φ : H →ₜ* G)
    (h : (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom x = 0) :
    ∃ P : X, ∀ g, eval (rep x) (φ g) = X.ρ (φ g) P - P := by
  let f := 𝟙 (TopRep.res φ.toMonoidHom X)
  let z := cocyclesMap φ f 1 (X := X) |>.hom (rep x)
  have hz : (π (TopRep.res φ.toMonoidHom X) 1).hom z = 0 := by
    have e := ConcreteCategory.congr_hom (π_map φ f 1 (X := X)) (rep x)
    change (ContinuousCohomology.map φ f 1 (X := X)).hom ((π X 1).hom (rep x)) =
      (π (TopRep.res φ.toMonoidHom X) 1).hom z at e
    rwa [← e, pi_rep]
  obtain ⟨P, hP⟩ := (zero_iff _).1 hz
  refine ⟨P, fun g => ?_⟩
  have e : ((homogeneousCochains (TopRep.res φ.toMonoidHom X)).iCycles 1).hom z =
      ((cochainsMap φ f (X := X)).f 1).hom (((homogeneousCochains X).iCycles 1).hom (rep x)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := X)) 1) _
  specialize hP g
  unfold eval cochain at hP
  rw [e] at hP
  change cochain (rep x) (φ 1) (φ g) = X.ρ (φ g) P - P at hP
  rw [map_one] at hP
  exact hP

section Places

open Field
variable {K L M : Type} [Field K] [Field L] [Field M]

/-- The embedding used by Mathlib to restrict automorphisms. -/
def lift (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

local instance : CoeFun (absoluteGaloisGroup K)
    (fun _ => AlgebraicClosure K → AlgebraicClosure K) :=
  ⟨fun g => g.toAlgHom⟩

lemma lift_base (f : K →+* L) (x : K) :
    lift f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

lemma lift_action (f : K →+* L) (g : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    lift f (absoluteGaloisGroup.map f g x) = g (lift f x) := by
  let := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

lemma conjugate (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : absoluteGaloisGroup K, ∀ x, i (τ x) = j x := by
  let := i.toAlgebra
  let := (i.comp (algebraMap K _)).toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

/-- Vanishing after restriction persists under changing the completion model or
the embedding of algebraic closures. The change of lift contributes a coboundary. -/
lemma local_coboundary {A : TopRep ℤ (absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (i : AlgebraicClosure K →+* AlgebraicClosure M)
    (hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : absoluteGaloisGroup M → absoluteGaloisGroup K)
    (hr : ∀ g u, i (r g u) = g (i u)) :
    ∃ Q : A, ∀ g, eval (rep x) (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hP⟩ := local_zero x (absoluteGaloisGroup.map f) hx
  obtain ⟨τ, hτ⟩ := conjugate i ((lift b).comp (lift f)) (fun u => by
    rw [RingHom.comp_apply, lift_base, lift_base, hi])
  refine ⟨A.ρ τ P - eval (rep x) τ, fun g => ?_⟩
  let σ := absoluteGaloisGroup.map b g
  let s := absoluteGaloisGroup.map f σ
  have he : r g * τ = τ * s := by
    apply AlgEquiv.ext
    intro u
    apply i.injective
    change i (r g (τ u)) = i (τ (absoluteGaloisGroup.map f (absoluteGaloisGroup.map b g) u))
    rw [hr, hτ, hτ, RingHom.comp_apply, RingHom.comp_apply, lift_action, lift_action]
  have hc := congrArg (eval (rep x)) he
  rw [crossed, crossed, show eval (rep x) s = _ from hP σ, map_sub] at hc
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  exact (eq_sub_of_add_eq hc).trans (by abel)

end Places

end OAI.NumberTheory.ShaCohomology
