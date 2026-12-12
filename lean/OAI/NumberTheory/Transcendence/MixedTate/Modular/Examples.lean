module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ZetaExtensions

/-! # Output targeted by the geometry

It suffices to construct one example for each orbit and weight.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix

variable {O : Orbit} {m : ℕ}

/-- An example in adapted coordinates. -/
structure Example (H : HomologyData O m) (x : O → ℂ) where
  u : O.Ax → ℂ
  t : Gauge ratInC → O.Ax → ℂ
  centered (i : HT) : t (hg i) = u - (H.V.T (hg i)).val *ᵥ u
  real : O.c.val *ᵥ u = starRingEnd ℂ ∘ u
  calibration : H.W.ExactFormula x u
  nori : ar (H.V.affineExtension u t)
  path : RegPathTest.Generate (ASys.geom (H.V.affineExtension u t))

def Examples : Prop :=
  ∀ (O : Orbit) (m : ℕ), ∃ H : HomologyData O m,
    (∃ W : PureWitness O m (arH H.V), W.MuModel) ∧
    ∃ x, H.W.MinusGenerator x ∧ Nonempty (Example H x)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
