module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.HeightSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.D.DistanceSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.G.PeriodField
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

def GeoHeight : Prop := ∀ pp, HeightResults (Geometric pp).periodField

def GeoIrrationality : Prop := ∀ pp, IrrationalityResults (Geometric pp).periodField

def GeoDistance : Prop := ∀ pp, DistanceResults (Geometric pp).periodField

end OAI.NumberTheory.Transcendence.MumfordTate.D
