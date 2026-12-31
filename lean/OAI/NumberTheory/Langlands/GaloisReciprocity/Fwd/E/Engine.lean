module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ori
public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Engine for a dual graph dictionary and its tangent-score display. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Probability.Langlands

open ProbabilityTheory Response Cov
open scoped Topology

open scoped InnerProductSpace

abbrev VecN (n : ℕ) := Cov.Vec (Fin n)

structure Engine (n : ℕ) (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  X : Type
  [metric : MetricSpace X]
  [complete : CompleteSpace X]
  [cat : CAT0 X]
  p : X
  bath (b : Ori) : Bath (Fin n) p
  graph (b : Ori) : Graph (bath b) M
  dual : (graph .low).Dual (graph .high)

attribute [instance] Engine.metric Engine.complete Engine.cat

namespace Engine

variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable (e : Engine n M)

/-- Pairing of line tangents at the base. -/
def tangent (b : Ori) (v : M) (x : VecN n) (c : Ori) (w : M) (y : VecN n) : ℝ :=
  ((e.graph b).line v x).tpair ((e.graph c).line w y) e.p

structure Wake (v : M) : Prop where
  calib : (e.graph .low).Calibrated v
  oppose {x : VecN n} (hx : x ≠ 0) : e.tangent .low v x .high v x = -1

/-- Display (both orientations) on a common probability lattice. -/
structure Panel (A : Type) [CompleteLattice A] [Ranked A] where
  tone : Ori → M → VecN n → Score2 A
  rank : rk (⊤ : A) = 1
  pair (b v) {x : VecN n} (hx : x ≠ 0) (c w) {y : VecN n} (hy : y ≠ 0) :
    (tone b v x).pair (tone c w y) = e.tangent b v x c w y
  law (b v) {x : VecN n} (hx : x ≠ 0) : (tone b v x).law = gaussianReal 0 1
  rectangle (v : M) {x y : VecN n} (h : LinearIndependent ℂ ![x,y]) (a d : ℝ) :
    rk ((tone .low v x).ge a) * rk ((tone .low v y).ge d) ≤
      rk ((tone .low v x).ge a ⊓ (tone .low v y).ge d)

end Engine

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
