module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Charm
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.EnamelSame
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FuelExists
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement

/-!
# Agreement of selectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

namespace Pen

variable (P : g.Pen W) {r r' : (B.script S W).Record}

variable (n : r'.tray.Names) (e : r'.Enlarges r)

private theorem full_same {N : Ac} {X Y : N} (h : X = Y) :
    (Slice.full X).Same (.full Y) := by
  cases h
  exact .refl _

include n e

theorem initial_same : Chart.Agrees r.tray.badges (P.initial r) (P.initial r') := by
  have m := P.ready.on.agrees n e.sub
  refine ⟨m, ?_, ?_⟩
  · intro A a
    have z : Badges.withZoom A r.tray.badgeZoom = Badges.withZoom A r'.tray.badgeZoom :=
      Badges.withZoom_congr fun b hb => zoom n e.sub b (a hb)
    change (P.charm _ (r.plan _)).Same (P.charm _ (r'.plan _))
    erw [← z, e.agrees _ (Badges.withZoom_mono a)]
    exact .refl _
  · intro c f
    exact full_same (congrArg (fun x => P.H x.col) (m.cell f))

theorem piece_same [FurnaceKit] :
    Chart.Agrees r.tray.badges (P.piece r) (P.piece r') :=
  enamel_same (r := g.back) P.T g.rank
    (FurnaceKit.law.same g.furnace (zoom n e.sub))
    (P.initial_same n e)

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
