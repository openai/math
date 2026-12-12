module

public import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-! # Continuous maps on complex fibers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {X : SchFT K} {s : (Sp K).pt ℂ}

/-- The continuous map on fibers induced by a morphism over the base field. -/
abbrev mapComplexFiber {Y : SchFT K} (f : Y ⟶ X) :
    C(Y.pt s, X.pt s) := ⟨_, f.continuous_pt s⟩

/-- The continuous inclusion of a fiber of complex points. -/
abbrev includeComplexFiber (X : SchFT K) :
    C(X.pt s, X.X.pt ℂ) := ⟨_, continuous_subtype_val⟩

/-- The induced map from a complex fiber to the complex points of the target. -/
abbrev mapIntoComplexPoints {Y : SchFT K} (f : Y ⟶ X) :
    C(Y.pt s, X.X.pt ℂ) := (includeComplexFiber X).comp (mapComplexFiber f)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
