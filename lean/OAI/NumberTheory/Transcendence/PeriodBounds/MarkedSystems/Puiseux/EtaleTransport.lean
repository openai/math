module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
public import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap

/-!
# Étale paths transporting solutions along Puiseux series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open AlgebraicGeometry

variable {A : Type} [CommRing A]

/-- Route between two ring points. -/
abbrev Route (x y : A →+* ℂ) := OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath (Sp.pt x) (Sp.pt y)

/-- The given étale path transports solutions by Puiseux series and
coefficient conjugation. -/
structure Transports [ConnectedSpace (PrimeSpectrum A)] (s t : Setting A) (σ : ℂ →+* ℂ)
    {x y : A →+* ℂ} (p : Route x y) : Prop where
  source : s.Reports x
  target : t.Reports y
  conjugate : Conjugate s t σ
  followsTrSol {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B]
    (u : Sol (Arch.toGeomPt (Sp.pt x)).rv B) : Follows s t σ u.toRingHom (p.trSol u).toRingHom

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
