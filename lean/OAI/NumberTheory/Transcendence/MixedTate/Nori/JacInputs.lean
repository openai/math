module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Hodge
public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Spec

/-! # Compactifications and log inputs for Jacobian realization -/

@[expose] public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

abbrev HTracks := Tracks qbarHodgeGauge

class JacInputs : Prop where
  compact {X : SchFT qbar} (h : IsCompactCurve X) (x : SFT.base (Sp qbar) ⟶ X) :
    Jac.LogInput ((pair x).F qbarMap 1 1) (𝟙 X)
  open_curve {U : SchFT qbar} [IsQuasiProjective U.π] (h : IsCurve U)
    (x : Bool → (SFT.base (Sp qbar) ⟶ U)) :
    ∃ c : CurveCap U, Jac.LogInput ((pair (SFT.markMap x)).F qbarMap 1 1) c.j

end OAI.NumberTheory.Transcendence.MixedTate
