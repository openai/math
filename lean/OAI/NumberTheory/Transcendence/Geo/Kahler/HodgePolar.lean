module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeGauge

/-! # Polarization of the Hodge gauge from framed realizations -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Groups Cell

/-- Polarizations on smooth projective varieties for the geometric Hodge action. -/
class HodgePolar : Prop where
  polarizes [HBFinite] {k : Type} [Field k] (s : k →+* ℂ) :
    (hodgeGauge s weilParam).Polarizes

end OAI.NumberTheory.Transcendence.MumfordTate
