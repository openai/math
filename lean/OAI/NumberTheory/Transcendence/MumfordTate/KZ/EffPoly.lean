module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffCert
public import OAI.NumberTheory.Transcendence.Geo.SA.EffPolynomial

/-!
# Effectivity of polynomial systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect


open Geo Effective

theorem assemblyStepPoly [ESATheory] : PolyAPI where
  enum := by
    unfold Eqns
    eff
  solution := by
    unfold PolyImplicit.Solution PolyImplicit.jac
    esa_eff

end OAI.NumberTheory.Transcendence.Rect
