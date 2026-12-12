module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSP

/-!
# Compactification for invariant cycles

Input from weight theory: for a map Y→X from smooth projective
to smooth quasi-projective (both connected), every complex Betti
class on X has a replacement with the same pullback to Y, which
comes from a smooth projective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

def FromSP : Prop :=
  ∀ (X : SchFT qbar) [Smooth X.π] [IsQuasiProjective X.π] [ConnectedSpace X.X]
    (Y : SP) (f : Y.alg ⟶ X) (i : ℤ) (x : cohom ℂ (X.pt SP.qc) i),
    ∃ (Z : SP) (j : X ⟶ Z.alg) (z : Z.H ℂ i),
      pullH ℂ (f.an SP.qc) i (pullH ℂ (j.an SP.qc) i z) =
        pullH ℂ (f.an SP.qc) i x

end OAI.NumberTheory.Transcendence.MixedTate.Andre
