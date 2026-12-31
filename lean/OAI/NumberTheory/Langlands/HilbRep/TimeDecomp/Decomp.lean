module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.TimeMode.Mode
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Pure-point decompositions

A Hilbert representation of the time group exhibited as an orthogonal direct sum
of pure modes with finite multiplicities. Used for the harmonic representation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- A decomposition into pure modes with finite multiplicities. -/
structure TimeDecomp (H : HilbRep (TimeGroup K)) where
  /-- Multiplicity of a mode. -/
  mult : TimeMode K → ℕ
  /-- Isometric embeddings of the copies. -/
  emb (i : (m : TimeMode K) × Fin (mult m)) : i.1.Space →ₗᵢ[ℂ] H
  /-- Equivariance. -/
  emb_act (i z v) : emb i (i.1.act z v) = H.ρ z (emb i v)
  /-- This is a complete decomposition. -/
  sum : IsHilbertSum ℂ _ emb

/-- Index set of a decomposition. -/
abbrev TimeDecomp.Index {H : HilbRep (TimeGroup K)} (d : H.TimeDecomp) :=
  (m : TimeMode K) × Fin (d.mult m)

end OAI.NumberTheory.Langlands.HilbRep
