module

public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CurveLimit

/-!
# Limit interface

A variant of `force:limit`, transferring path tests instead of all-arc curvature.
Includes infimum recovery with barriers. Width-one tag limit,
no scaling, raw scene. Optional restriction to a tracer (e.g. a fixed
degree index).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Berk Sampling Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

/-- A tracer can be used if its status is constant along paths
and determined through positive depth. -/
structure Tracer (b : ℝ) (trace : Set C.Strings) : Prop where
  ball {x} : x ∈ trace → ∀ s > 0, C.ball x s ⊆ trace
  path {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {N : ℕ} {x : C.Path A} (hA : IsCurve A) (hx : x.Harbor b N) :
    (∃ z, x.strings z ∈ trace) → ∀ z, x.strings z ∈ trace

def crossBall (C' : Scene S F) (x : C.Strings) (s : ℝ) : Set C'.Strings :=
  {y | CrossNear (.const s) x y}

/-- Exact flat test within a region. -/
def FlatWS (u : C.Strings → ℝ) (B : Set C.Strings) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (_ : IsCurve A) (x : C.FlatArc A) (_ : ∀ z, x.strings z ∈ B),
    WPSHOn (inner F.K A) (fun z => -u (x.strings z))


variable {I : Type*} (U : UFrame I) (c : I → Scene S F)

/-- Pointwise convergence of tags to all depths. -/
def Converges : Prop := ∀ s, ∀ᶠ i in U.f, C.TagsNear (c i) s

/-- Pre-limit path hypotheses. -/
structure Ripple (b M : ℝ) (w : S.Panel → ℝ)
    (u : ∀ i, (c i).Strings → ℝ) (trace : Set C.Strings) : Prop where
  converges : C.Converges U c
  tracer : C.Tracer b trace
  flat {x} : x ∈ trace → ∀ s > 0, ∀ᶠ i in U.f,
    (∀ y ∈ C.crossBall (c i) x s, M ≤ u i y) ∧
    (c i).FlatWS (u i) (C.crossBall (c i) x s)
  path {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {N : ℕ} {x : C.Path A} (hA : IsCurve A) (hx : x.Harbor b N) :
    (∀ z, x.strings z ∈ trace) → ∀ ε > 0, ∀ᶠ i in U.f, ∀ y : (c i).Path A,
      y.Harbor b N → (∀ z, CrossNear (.const 1) (x.strings z) (y.strings z)) →
      (∀ z, M ≤ u i (y.strings z)) ∧
      AW (inner F.K A) ε (fun z => u i (y.strings z) - y.current w z)

def drift : Drift U C.Strings (fun i => (c i).Strings) where
  near s x _ y := CrossNear (.const s) x y
  mono h := fun hxy => hxy.mono (Shape.Depths.const_mono h)


open Classical in
def rise (trace : Set C.Strings) (u : ∀ i, (c i).Strings → ℝ) (x : C.Strings) : EReal :=
  if x ∈ trace then (C.drift U c).low u x else ⊤

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
