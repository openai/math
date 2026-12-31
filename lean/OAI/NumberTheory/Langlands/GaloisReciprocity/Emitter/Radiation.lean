module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Current
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.World.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory

import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.LanternEmit
import OAI.NumberTheory.Langlands.BlochKato.World.Settled

/-!
# Lamp prices from external marker estimates
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter

open LinearAlgebra.Langlands.MatrixTape ArithmeticIntersections Packet Mark BlochKato Section Fam Pressure

theorem radiation [Port.Observe] [StabilizeAPI] [Coupon] [ReplicaAPI]
    [AxisAPI] [OrdinaryAPI] [RRAPI] [Scope.RoomAPI] [Kit.SiteAPI] [Kit.StageValueAPI]
    [Kit.InvoiceAPI] [Motif.Pricing] [Stabilization] [DivisorTheory] : Emitter := by
  constructor
  intro _ _ _ K _ _ _ C n B E r s D S W _ _ _ hn hc hw hs b heat hk d flash
  have := b.finite_bad
  let := Fintype.ofFinite (C.surface S n).Bad
  have scene : W.stage.slots.Scene :=
    ⟨(Stabilization.priced W.stage W.full.indisc).seams, W.full.sat.sat⟩
  have := scene.divisorAlgebra
  apply Glimmer.emits hw.toAligned hs
    (World.Booth.withdraws _ (World.motifLaw _ hw.tallies 0))
    hn hc hk (hk.invoice.pays d) _ flash
  exact fun _ hb => (hb.current hk).lantern hb hk d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter
