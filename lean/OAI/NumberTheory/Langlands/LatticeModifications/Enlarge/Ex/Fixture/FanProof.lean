module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture

open XP Supply PIT

theorem prepareFan [Serre.Available.{0}] [Service] [Forge.DialLaw]
    [Forge.WheelLaw] [GridLaw]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {e : Fixture K T} {p s d} (h : e.Funds p s d) :
    e.FanReady s where
  live := fan_live h.lit.unary h.lit.pos
  receipt z hz := by
    have c := hz.calibrated h.backed
    have lic := Forge.WheelLaw.licit h.basic hz
    exact {
      calibrated := c
      covers := fan_covers h.age.nonempty h.lit.pos
      high := h.backed.life.polished.toStocked.high _ (fan_enters h.age.nonempty h.lit.pos)
      usage := lic.usage
      within l := (lic.ready h.basic).footprint l.level
      local_maps a := Forge.DialLaw.uses hz h.basic a
    }

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture
