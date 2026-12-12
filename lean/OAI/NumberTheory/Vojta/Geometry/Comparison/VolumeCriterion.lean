module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Comparison.LineBundles
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Volume characterization of Big -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge

variable {k : Type} [Field k] {X : Scheme.{0}}

abbrev globalModule (π : X ⟶ Sp k) (L : X.Line) : Module k Γ(sheaf L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp Sp.global.toRingHom)

def h0 (π : X ⟶ Sp k) (L : X.Line) : ℕ :=
  letI := globalModule π L
  Module.finrank k Γ(sheaf L, ⊤)

structure VolumeFacts (π : X ⟶ Sp k) (L : X.Line) : Prop where
  finite : letI := globalModule π L; Module.Finite k Γ(sheaf L, ⊤)
  eff : Eff L ↔ 0 < h0 π L
  growth : ∃ d : ℕ, ↑d = topologicalKrullDim X ∧
    (Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n)) ∧
    (Big L → ∃ C : ℕ, ∀ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n))

def VolumeSpec : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π] (L : X.Line),
    VolumeFacts π L

end OAI.NumberTheory.Vojta.Geometry
