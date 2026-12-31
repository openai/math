module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery

/-!
# Hourglass charger

On any sewn route we have PH at destination, the literal
single-lane endpoint. The hardware rates apply at all badges;
the context may already have an ordinary marker, but we do not
demand that its paid fastest badge be a marker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Patchwork Emission

set_option autoImplicit false

/-- Actual hardware. Use `slower` from the full sibling tray;
same position on destination. -/
def hardware {I : Type} {U : UFrame I} (p : Mount U)
    (r : I → RateCard) : Hardware I where
  col := p.col
  base i := p.scheme.base (p.draft i)
  slower i := (p.all.tray i).slower
  rate i := (r i).rate

structure Charger : Prop where
  ph [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {p : Mount U} {K : Ac.{0}} [Tensor K]
    {T : Theme I} {x : Years K T}
    {m n : T.Records} {r : I → RateCard} {w : Fibres x}
    {vol} {z : p.Route x m} :
    p.Stitch x m n r w vol → Weal z n r w vol →
    PH (z.dst.station U p.F) (z.y.viewer z.dst)
      (z.y.scenery.stamp z.dst p.F) (hardware p r)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
