module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Contract: Poincaré duality in the smooth proper case -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Betti

open AlgebraicGeometry

def CupPD : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) (d : ℕ),
    IsProper X.π → Smooth X.π → (∀ x, X.π.rdim x = d) →
    ∃ vol : cohom ℂ (X.pt (Sp.pt s)) (2*d) →ₗ[ℂ] ℂ,
      ∀ (i j : ℤ) (h : i+j=2*d), Function.Bijective ((cupH h).flip.compr₂ vol)

end OAI.NumberTheory.Transcendence.Betti
