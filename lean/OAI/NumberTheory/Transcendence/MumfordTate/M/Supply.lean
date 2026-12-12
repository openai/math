module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketAppend
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Coverage

/-! # Measurement for vertical periods and crystals -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Deep

def MeasuredB : Prop :=
  ∀ (pp : PP) [pp.Model], Measures (Geometric pp) tateSys B.BAppend

def MeasuredF : Prop :=
  ∀ (pp : PP) [pp.Model], tateSys.CrTate pPhi →
    Measures (Geometric pp) tateSys (F.Coverage pPhi)

end OAI.NumberTheory.Transcendence.MumfordTate.M
