module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Present
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.ManacleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit

/-! Sum-width authority through Day -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

theorem piazza [DayKit] : ∀ᶠ t in daytime, Piazza.Law t.W t.d t.r := by
  filter_upwards [port,permit] with t hp ha
  constructor
  · intro P I ι _ s K j g bare M v o y h hy
    have lot := ha P.p P.strong P.e P.l s.wa
    have out := Piazza.present h (hp P.toDonor).ignition hy lot.manacle
    exact out.mono fun _ e => e.1
  · intro P I ι _ s K j g bare M v o y h hy
    have lot := ha P.p P.strong P.e P.l s.wa
    have out := Piazza.present h (hp P.toDonor).ignition hy lot.manacle
    exact out.mono fun _ e => e.2

end OAI.NumberTheory.Langlands.LatticeModifications.Day
