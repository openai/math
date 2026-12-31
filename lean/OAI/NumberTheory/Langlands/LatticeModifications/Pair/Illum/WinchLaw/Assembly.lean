module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.WinchLaw.Winch
public import OAI.NumberTheory.Langlands.LatticeModifications.Winch.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast.GantryRide
public import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-! # Winch assembly at bare Years -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
open DG Supply PIT Emission Winch

set_option backward.isDefEq.lazyProjDelta false

theorem WinchLaw.assembly [DayLaw] [SealLaw] [Lab.BookLaw]
    [CastLaw] [CanvasLaw] [Rollout.Tools] :
    WinchLaw where
  slide {I _ _ f U F G m n c a b e _ _ _ _ _ _ _} x y h k l := by
    let s := (f.years I).stage U
    obtain ⟨w⟩ := Winch.kit s (sign e a).c k.plays.op.bank k.plays.good
    exact Winch.shift (e := k.showpiece) (t := l.showpiece) h (x.prod.valid.acoustic _)
      k.billboard.choose_spec.revel l.billboard.choose_spec.revel
      ((w.mast k.plays.op.clear).rides k.plays x.prod.valid)
      (w.haul h.includes k.plays.op.clear l.plays.op.clear G.plainHead.eff
        (v := (s.scene G n).gen c)
        (fun _ _ _ _ _ he => by
          apply y.prod.same; exact he)
        ((w.mast l.plays.op.clear).rides l.plays y.prod.valid))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
