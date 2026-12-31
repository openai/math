module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Pit
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
import OAI.NumberTheory.Langlands.LatticeModifications.Front
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight

/-!
# Ushers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

theorem Opera.ushers [Test.PushLaw] [Serre.Available.{0}] (o : Opera x y v U w) :
    Ushers o where
  support := o.ready.supports
  forward h := o.ready.width_le (Shuttle.Yard.forward h)
  askable := o.links.askable o.ready.slots
    o.credit.good_left.toRanked o.credit.good_right.toRanked o.sat
  boost t := ⟨_, t.fits.over⟩
  go t a b m h := by
    exact Program.Go.wl (o.links.left.packet a).ok (o.links.left.packet b).ok t.overture.ok
      (o.links.left.go h b.ok)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
