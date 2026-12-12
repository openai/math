module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-! # Smooth projective varieties for André motives -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

/-- Bundled connected smooth projective varieties over the algebraic numbers. -/
@[ext] structure SP where
  alg : SchFT qbar
  [smooth : Smooth alg.π]
  [projective : IsProjective alg.π]
  [connected : ConnectedSpace alg.X]

attribute [instance] SP.smooth SP.projective SP.connected

namespace SP

abbrev qc : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

variable (X : SP)

def dim : ℕ := X.alg.π.rdim (Classical.ofNonempty)

abbrev pt : Type := X.alg.pt qc

abbrev H (R : Type) [CommRing R] : ℤ → Type := fun i => Betti.cohom R X.pt i

def projectiveSpace (ι : Type) [Finite ι] [Nonempty ι] : SP where
  alg := PSpace.rel ι (Sp qbar)
  connected := by
    change ConnectedSpace ↥(Sp qbar ⨯ PSpace ι)
    infer_instance

end SP

end OAI.NumberTheory.Transcendence.MixedTate.Andre
