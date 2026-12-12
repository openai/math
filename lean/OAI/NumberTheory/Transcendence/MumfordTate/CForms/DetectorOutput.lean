module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPairs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs

/-! # Detector output interface -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Detector Groups Filter AlgebraicGeometry

/-- Crystalline detection for geometric systems. -/
def DetectorOutput (R : FrameRule ⊥ (RI ⊥)) (φ : Phi) : Prop :=
  ∀ {n : ℕ} (B : Box n) (X : SchFT ℚ) (_ : Smooth X.π) (_ : IsProjective X.π)
    (x : X.X.pt (B.R (Vertex.full n))) (_ : B.Faces x)
    {ι : Type} [DecidableEq ι] [Fintype ι] (r : (Cell.single X).Frames
      (algebraMap ℚ ℂ) ((n:ℤ)+1) ι),
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i, ∃ j : ℚ_[p.val] →+* ℂ, Detects (p := p) j (n+1)
      ((R.obj r).cr φ p i).val.mulVecLin (B.pairs X x r.d)

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
