module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import OAI.NumberTheory.Langlands.Hyper.Grade.Projection
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Subcomplexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]

section Grade

variable [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]

def Grade.sub (g : Grade k V) (S : Submodule k V) (h : ∀ t, ∀ x ∈ S, g.scale t x ∈ S) :
    Grade k S where
  scale t := (g.scale t).restrict (fun _ => h t _)
  spanning P homog add x := by
    let y (i) : S := ⟨_, g.proj_mem S h x.property i⟩
    obtain ⟨s,hs⟩ := g.decomposition x
    have e : ∑ i ∈ s, y i = x := by
      apply S.subtype_injective
      rw [map_sum]
      exact hs
    rw [← e]
    clear e hs
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact homog 0 _ Weight.zero
    | @insert i _ hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (homog i _ (fun t => Subtype.ext (g.homog_proj i x t))) ih

end Grade

structure Subcomplex (V : Coeff k C) where
  s (X : C) : Submodule k (V.obj X)
  res {X Y} (u : X ⟶ Y) : ∀ x ∈ s Y, V.res u x ∈ s X
  scale (X) (t) : ∀ x ∈ s X, (V.dg X).scale t x ∈ s X
  d (X) : ∀ x ∈ s X, (V.dg X).d x ∈ s X


variable {V W : Coeff k C} {m : ℤ}

namespace Subcomplex

variable [CharZero k] (A : Subcomplex V)

abbrev coeff : Coeff k C where
  obj X := A.s X
  res u := (V.res u).restrict (fun _ => A.res u _)
  res_id X := LinearMap.ext fun x => Subtype.ext (show V.res (𝟙 X) x = _ from by simp)
  res_comp u v _ := Subtype.ext (V.res_comp u v _)
  dg X :=
    { (V.dg X).sub _ (A.scale X) with
      d := (V.dg X).d.restrict (fun _ => A.d X _)
      degree_d := fun t x => Subtype.ext ((V.dg X).degree_d t x)
      dd := fun _ => Subtype.ext ((V.dg X).dd _) }
  degree_res u t _ := Subtype.ext (V.degree_res u t _)
  d_res u _ := Subtype.ext (V.d_res u _)

def incl : Cycle A.coeff V 0 :=
  .mk (fun X => (A.s X).subtype) (fun _ _ => rfl)
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) (fun _ _ => rfl)

def lift (f : Cycle W V m) (h : ∀ X x, f.app X x ∈ A.s X) : Cycle W A.coeff m :=
  .mk (fun X => (f.app X).codRestrict _ (h X)) (fun u x => Subtype.ext (f.natural u x))
    (fun _ _ _ => Subtype.ext (f.degree ..)) (fun _ _ => Subtype.ext (f.comm ..))

end Subcomplex

abbrev Cycle.ker (f : Cycle V W 0) : Subcomplex V where
  s X := LinearMap.ker (f.app X)
  res u _ hx := by
    rw [LinearMap.mem_ker] at *
    rw [← f.natural, hx, map_zero]
  scale _ _ _ hx := by
    rw [LinearMap.mem_ker] at *
    rw [← (f.degree _).eq, hx, map_zero]
  d _ _ hx := by
    rw [LinearMap.mem_ker] at *
    rw [← f.comm, hx, map_zero]

end OAI.NumberTheory.Langlands.Hyper
