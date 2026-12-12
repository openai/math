module

public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff
public import OAI.NumberTheory.Transcendence.Lefschetz.Move
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Topological conditions for stiffness

We give the interface used to establish `Cell.Stiff`: it suffices to
check rigidity (the probe condition) for each entry. In turn this holds
under geometric conditions, such as for a proper map admitting
local product charts.
-/

@[expose] public section

open CategoryTheory Topology Set

namespace OAI.NumberTheory.Transcendence.Betti

open SpaceOver

section
variable {B U : Type} [TopologicalSpace B] [TopologicalSpace U]

/-- Computation of cohomology over collapsing probes. -/
structure SpaceOver.Rigid (X : SpaceOver B) (s : C(U, B)) : Prop where
  qiso (A : Type) [AddCommGroup A]
      {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
      (f : C(T, U)) (t : T) (h : Collapses t) {b : B} (ht : s (f t) = b) :
      (pull A ((SpaceOver.ev (s.comp f) t ht).app X).hom).Qiso

lemma SpaceOver.Rigid.comp {X : SpaceOver B} {s : C(U, B)} (h : X.Rigid s)
    {V : Type} [TopologicalSpace V] (g : C(V, U)) : X.Rigid (s.comp g) where
  qiso A _ _ _ _ _ f t ht _ e := h.qiso A (g.comp f) t ht e

end

class StiffTopology : Prop where
  termwise {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
      {s : C(U, B)} (X : Cell (SpaceOver B)) (h : ∀ i, (X.X i).Rigid s) :
      X.Stiff (𝟭 _) s
  rigid_of_embedding {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
      {X Y : SpaceOver B} (j : X ⟶ Y) (e : IsEmbedding j.hom)
      (proper : IsProperMap Y.π) (sep : IsSeparatedMap Y.π)
      {s : C(U, B)} (move : ∀ y, Y.π y ∈ range s → CanMove Y.π (range j.hom) y) :
      X.Rigid s
  rigid_constant {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
      (X : TopCat.{0}) (s : C(U, B)) :
      ((constant B).obj X).Rigid s

variable [StiffTopology] {B U : Type} [TopologicalSpace B] [TopologicalSpace U]

lemma SpaceOver.rigid_of_move (X : SpaceOver B)
    (proper : IsProperMap X.π) (sep : IsSeparatedMap X.π)
    {s : C(U, B)} (move : ∀ x, X.π x ∈ range s → CanMove X.π ∅ x) :
    X.Rigid s := by
  apply StiffTopology.rigid_of_embedding (𝟙 X) .id proper sep
  intro y hy
  rw [show range (𝟙 X : X ⟶ X).hom = ∅ᶜ by simp]
  exact (move y hy).compl

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable [StiffTopology] {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
  {C : Type*} [Category* C]

lemma stiff_of_rigid {X : Cell C} {D : C ⥤ SpaceOver B} {s : C(U, B)}
    (h : ∀ i, (D.obj (X.X i)).Rigid s) :
    X.Stiff D s :=
  (X.stiff_map_iff D (𝟭 _) s).mp (StiffTopology.termwise _ h)

lemma stiff_constant (X : Cell C) (F : C ⥤ TopCat.{0}) (s : C(U, B)) :
    X.Stiff (F ⋙ SpaceOver.constant B) s :=
  stiff_of_rigid fun _ ↦ StiffTopology.rigid_constant ..

end OAI.NumberTheory.Transcendence.Cell
