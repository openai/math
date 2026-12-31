module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Jet
public import OAI.NumberTheory.Langlands.LatticeModifications.Hubcap
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Stride
public import OAI.NumberTheory.Langlands.LatticeModifications.PostageX

/-!
# Postage for freely assigned chip widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


namespace Beacon

open Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  (o : Beacon B I) (l : S.Scope o.p)

def MailX : Prop :=
  ∀ {y} {U : UFrame I} {T : I → Terrain l y} {t A j}
    {f : Fleck (fun i => (T i).venue) j} {x k a},
    Anchored U T t A f →
    (y j).Ordinary →
    A.slots = {j} →
    S.clock.Native o.p ((y j).order false) f.blot.w →
    (∃ r, f.FirstLight U r) →
    Jet.Mint x →
    Jet U x k a A →
    ∀ u > 0, ∀ η > 0, ∃ W, o.TicketX (landX T t x k) U A f u η W

end Beacon
end OAI.NumberTheory.Langlands.LatticeModifications.Point
