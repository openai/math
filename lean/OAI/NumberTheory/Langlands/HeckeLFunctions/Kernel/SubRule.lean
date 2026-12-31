module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Regularized substitutions on powers: formal part

Paper 3 §§26,29. Generator formulas and functoriality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open FundamentalCurve.Context CategoryTheory

variable (Z D A : Type) [Group Z]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A]

/-- Regularized divisor profiles: unary part with values in D, graph
part (one profile per pair) with values in A. -/
abbrev Profiles (n : ℕ) :=
  (Fin n → D) × (PairIdx n → A)

/-- Substitution data on the terms: action on unary and graph,
check on graph, and regularized diagonal from graph to unary. -/
structure SubRule where
  unary : Z → D →ₗ[ℂ] D
  both : Z → Z → A →ₗ[ℂ] A
  swap : A →ₗ[ℂ] A
  collapse : A →ₗ[ℂ] D

variable {Z D A} {m n : ℕ}

namespace Profiles

def vertex (i : Fin n) : D →ₗ[ℂ] Profiles D A n :=
  (LinearMap.single ℂ (fun _ => D) i).prod 0

def edge (p : PairIdx n) : A →ₗ[ℂ] Profiles D A n := by
  classical
  exact LinearMap.prod 0 (LinearMap.single ℂ (fun _ => A) p)

variable {X : Type} [AddCommGroup X] [Module ℂ X]

def build (v : Fin n → D →ₗ[ℂ] X) (e : PairIdx n → A →ₗ[ℂ] X) :
    Profiles D A n →ₗ[ℂ] X where
  toFun f := ∑ i, v i (f.1 i) + ∑ p, e p (f.2 p)
  map_add' _ _ := by simp [Finset.sum_add_distrib]; exact add_add_add_comm ..
  map_smul' _ _ := by simp [Finset.smul_sum]

variable (v : Fin n → D →ₗ[ℂ] X) (e : PairIdx n → A →ₗ[ℂ] X)

lemma build_vertex (i x) : build v e (vertex i x) = v i x := by
  simp [build, vertex, Pi.single_apply, apply_ite]

lemma build_edge (p y) : build v e (edge p y) = e p y := by
  classical
  simp [build, edge, Pi.single_apply, apply_ite]

lemma decomp (f : Profiles D A n) :
    (∑ i, vertex i (f.1 i)) + ∑ p, edge p (f.2 p) = f := by
  classical
  ext
  all_goals simp [vertex, edge, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma ext_linear {f g : Profiles D A n →ₗ[ℂ] X}
    (v : ∀ i x, f (vertex i x) = g (vertex i x))
    (e : ∀ p y, f (edge p y) = g (edge p y)) : f = g := by
  apply LinearMap.ext
  intro z
  rw [← decomp z]
  simp only [map_add, map_sum, v, e]

end Profiles

namespace SubRule

open Profiles

variable (R : SubRule Z D A)

structure Laws : Prop where
  unary_one (x) : R.unary 1 x = x
  unary_mul (r s x) : R.unary (r*s) x = R.unary s (R.unary r x)
  both_one (y) : R.both 1 1 y = y
  both_mul (r s t u y) : R.both (r*t) (s*u) y = R.both t u (R.both r s y)
  swap_swap (y) : R.swap (R.swap y) = y
  both_swap (r s y) : R.both r s (R.swap y) = R.swap (R.both s r y)
  collapse_swap (y) : R.collapse (R.swap y) = R.collapse y
  collapse_both (r y) : R.collapse (R.both r r y) = R.unary r (R.collapse y)

def ordered (i j : Fin n) : A →ₗ[ℂ] Profiles D A n :=
  if h : i < j then edge ⟨i,j,h⟩
  else if h : j < i then (edge ⟨j,i,h⟩).comp R.swap
  else (vertex i).comp R.collapse

omit [Group Z] in
lemma ordered_lt {i j : Fin n} (h : i < j) (y) :
    R.ordered i j y = edge ⟨i,j,h⟩ y := by simp [ordered, h]

omit [Group Z] in
lemma ordered_gt {i j : Fin n} (h : j < i) (y) :
    R.ordered i j y = edge ⟨j,i,h⟩ (R.swap y) := by simp [ordered, h, not_lt.mpr h.le]

omit [Group Z] in
lemma ordered_self (i : Fin n) (y) :
    R.ordered i i y = vertex i (R.collapse y) := by simp [ordered]

/-- Regularized profile substitution. -/
def pull (s : free Z m ⟶ free Z n) : Profiles D A n →ₗ[ℂ] Profiles D A m :=
  build
    (fun i => (vertex (s.label i).leg).comp (R.unary (s.label i).z))
    (fun p => (R.ordered (s.label p.i).leg (s.label p.j).leg).comp
        (R.both (s.label p.i).z (s.label p.j).z))

lemma pull_vertex (s : free Z m ⟶ free Z n) (i x) :
    R.pull s (vertex i x) = vertex (s.label i).leg (R.unary (s.label i).z x) :=
  build_vertex ..

lemma pull_edge (s : free Z m ⟶ free Z n) (p y) :
    R.pull s (edge p y) = R.ordered (s.label p.i).leg (s.label p.j).leg
      (R.both (s.label p.i).z (s.label p.j).z y) :=
  build_edge ..

namespace Laws

variable {R} (h : R.Laws)
include h

lemma ordered_swap (i j : Fin n) (y) :
    R.ordered j i (R.swap y) = R.ordered i j y := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ordered_gt _ hij, ordered_lt _ hij, h.swap_swap]
  · rw [ordered_self, ordered_self, h.collapse_swap]
  · rw [ordered_lt _ hji, ordered_gt _ hji]

lemma pull_ordered (s : free Z m ⟶ free Z n) (i j y) :
    R.pull s (R.ordered i j y) = R.ordered (s.label i).leg (s.label j).leg
      (R.both (s.label i).z (s.label j).z y) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ordered_lt _ hij, pull_edge]
  · rw [ordered_self, pull_vertex, ordered_self, h.collapse_both]
  · rw [ordered_gt _ hji, pull_edge, h.both_swap, h.ordered_swap]

lemma pull_id : R.pull (𝟙 (free Z n)) = LinearMap.id := by
  apply ext_linear
  · intros; simp [pull_vertex, h.unary_one]
  · intro p y; simp [pull_edge, h.both_one, ordered_lt _ p.lt]

lemma pull_comp {l} (s : free Z m ⟶ free Z n) (t : free Z l ⟶ free Z m) :
    R.pull (t ≫ s) = (R.pull t).comp (R.pull s) := by
  apply ext_linear
  · intros; simp [pull_vertex, h.unary_mul]
  · intros; simp [pull_edge, h.pull_ordered, h.both_mul]

end Laws

end SubRule
end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
