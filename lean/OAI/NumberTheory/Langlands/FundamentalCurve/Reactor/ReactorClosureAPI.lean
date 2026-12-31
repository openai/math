module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Initialize
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Snap
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Hangar
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FuelClosureLimAPI

/-!
# Closure of ReactorAPI

Nearest-rank moment comparison.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

public theorem reactorAPI :
    ReactorAPI := by
  have : Entangle.EnergyTheory.{0} := Entangle.EnergyTheory.proved
  have : Entangle.LimAPI.{0,0,0} := Entangle.limAPI
  constructor
  intro Ω _ μ _ β σ cost h data hi hd pos neg
  obtain ⟨I,U,_,⟨m⟩⟩ := data.machine
  obtain ⟨f⟩ := m.fleet (fun _ => Machine.snap)
  exact f.settlement hi hd pos neg

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
