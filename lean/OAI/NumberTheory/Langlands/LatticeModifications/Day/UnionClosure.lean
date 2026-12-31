module
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Salary
import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Brace.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Act
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.ManacleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.BlinkClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

attribute [local instance] Place.Podium.minusQ

theorem republic [DayKit] : ∀ᶠ t in daytime, Union.Republic t.W t.d t.r := by
  filter_upwards [port, permit] with t hp ha
  have := Stern.api
  have := Oriel.whAPI
  have := Oriel.blink
  constructor
  intro P I ι _ s K j g bare M v o h
  have lot := ha P.p P.strong P.e P.l s.wa
  have pin := h.pin (hp P.toDonor).ignition lot.manacle (s.wa.fuel.symm ▸ lot.warm)
  refine pin.quest ?_ ?_
  · intro c w d
    exact Stern.tick _ _ _ _ _ _ (KH.slit_compat s.wa s.m s.H d) fun i X =>
      ⟨_, P.act.A.op.eval_tick (Cloud.normalize s.H) d X⟩
  · obtain ⟨_,_,hb⟩ := pin.lit
    exact fun c => Oriel.Blink.same hb c

end OAI.NumberTheory.Langlands.LatticeModifications.Day
