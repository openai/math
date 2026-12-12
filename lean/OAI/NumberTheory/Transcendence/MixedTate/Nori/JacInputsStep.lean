module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacInputs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairLog
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.SnCap
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Jacobian log inputs from SNC pair filtration -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

public theorem JacInputs.assemblyStep [QConnectivity] [QDimension] [Resolution] [PairLog] :
    JacInputs where
  compact {X} h x := by
    have := h.smooth; have := h.projective
    have : Smooth (SFT.base (Sp qbar)).π := inferInstanceAs (Smooth (𝟙 (Sp qbar)))
    have : IsQuasiProjective (SFT.base (Sp qbar)).π :=
      inferInstanceAs (IsQuasiProjective (𝟙 (Sp qbar)))
    exact PairLog.periods (SnPair.compact X) x qbarMap
  open_curve h x := by
    obtain ⟨S,rfl,I,_,d,cap⟩ := h.sncap
    have := IsProjective.isQuasiProjective (SFT.markObj (Sp qbar) Bool).π
    exact ⟨⟨_, _, d, _, cap⟩, PairLog.periods S (SFT.markMap x) qbarMap⟩

end OAI.NumberTheory.Transcendence.MixedTate
