module

public import OAI.NumberTheory.Transcendence.Geo.An.Affine
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-! # Analytification of affine space in SFT -/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Analytic affine space identifies with complex coordinate space. -/
abbrev affSpacePtHomeo (n : Type) [Finite n] (s : S.pt ℂ) :
    (affSpace n S).pt s ≃ₜ (n → ℂ) :=
  AffineSpace.anHomeomorph n s

lemma contractibleSpace_affSpace (n : Type) [Finite n] (s : S.pt ℂ) :
    ContractibleSpace ((affSpace n S).pt s) :=
  (affSpacePtHomeo n s).contractibleSpace

end AlgebraicGeometry.SFT
