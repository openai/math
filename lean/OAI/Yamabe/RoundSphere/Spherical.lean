module

public import OAI.Yamabe.Manifolds.Space.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A manifold is diffeomorphic to the standard four-sphere if it admits a homeomorphism to the unit sphere in Euclidean five-space that is smooth in both directions. -/

namespace OAI

/-! Hypothesis obtained from a putative diffeomorphism to the sphere. -/

public section

namespace Yamabe.RoundSphere

open Manifolds

abbrev R5 := EuclideanSpace ℝ (Fin (4 + 1))
abbrev S4 := ↥(Metric.sphere (0 : R5) 1)

/-- Diffeomorphic to the four-sphere (as embedded in Euclidean space). -/
@[expose] def DiffeomorphicSphere (X : Type) [TopologicalSpace X] [Space X] : Prop :=
  ∃ e : X ≃ₜ S4, Smooth ⊤ e ∧ Smooth ⊤ e.symm

end Yamabe.RoundSphere

end

end OAI
