module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-! # Line of a boundary -/

@[expose] public section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

/-- For an effective Cartier divisor: choose a line with a regular section cutting
out that divisor. (Otherwise arbitrary.) -/
def cartierPair (I : X.IdealSheafData) : X.Line × X.Raw :=
  Classical.epsilon fun p => p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}

/-- `O(D)` for an effective Cartier divisor given by its ideal. -/
def cartierLine (I : X.IdealSheafData) : X.Line := (cartierPair I).1

/-- Section cutting out the divisor. -/
def cartierSection (I : X.IdealSheafData) : X.Raw := (cartierPair I).2

/-- Ideal of the (reduced) closure of the set. -/
def boundaryIdeal (D : Set X) : X.IdealSheafData :=
  vanishingIdeal ⟨closure D, isClosed_closure⟩

/-- `O(D)` where the closed set is given its reduced structure;
to be used when that structure is an effective Cartier divisor. -/
def boundaryLine (D : Set X) : X.Line :=
  cartierLine (boundaryIdeal D)

def boundarySection (D : Set X) : X.Raw :=
  cartierSection (boundaryIdeal D)

end OAI.NumberTheory.Vojta.Geometry
