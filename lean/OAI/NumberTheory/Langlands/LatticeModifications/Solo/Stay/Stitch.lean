module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene

/-!
# Accruing the Era mask at a sticker

At a stationary appointment, fix a sticker (one positive width evaluation,
with both slots marked). The test `Accrues`: does a subspace, on this year's
slot section, *mean* the arithmetic contact mask? Pull back under ordinary
positive issuance (`feed`). At actual donor specialization it must cut out,
in recession, exactly the annihilator of the matched point rectangles of
the slot; this is expressed by adding a passive battery (the chart)
to move freely between amplified and explicit predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay

open ArithmeticIntersections Arith Supply Emission Stereo Anchor Almanac Cuisine.Tide ArithmeticShtukas Choreo Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable (P : Stay W) {a : S.QuakeShape}
  (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ)
  {I : Type} (U : UFrame I)
  (m : (P.seat.script.theme I).Records)
  (z : Buoy I W.bg.N.op)

namespace Stamp

/-- The log format (one element per year). -/
abbrev Log (I : Type) := Σ _ : I, Unit
abbrev timing : UFrame (Log I) := U.bind fun _ => ⟨pure ()⟩

abbrev post (i : Log I) :=
  z.toSticker.shipment θ.pair.x θ.pair.y m.tray i.1
abbrev word (i : I) := z.toSticker.word m.tray i

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

abbrev actual : Placard P.out (θ.dial j).b (fun _ => t) (post P θ m z) :=
  prospectus ..

abbrev radio : Radio W.shop (fun _ : I => P.seat.sys) :=
  fun i => ⟨P.seat.tailor, (), m i, z.bag i, z.aux i⟩

abbrev src (i : I) := (radio P m z i).shot.src

abbrev Domain := ∀ i, P.out.Cuts S (word P m z i)
abbrev DomainLog := ∀ i : Log I, P.out.Cuts S (word P m z i.1)
abbrev Bank := ∀ i, P.seat.dress.port.sys.pred (src P m z i)
abbrev Storage (charts : I → W.book.Chart) :=
  ∀ i, P.seat.sys.op.pred (W.M.bat (charts i) ⊗ₒ src P m z i)

def Earned (Ω : Plaque S) (p : DomainLog P m z) : Prop :=
  (actual P t θ j m z).Earns (timing U) Ω p

/-- The anniversary glare at recession, passive. -/
def film (i : I) (p : P.out.Cuts S (word P m z i)) :
    P.out.sys.op.pred (src P m z i) :=
  let L := P.out.sys.op
  L.ten.cyl (z.aux i) (L.ten.cyl (W.foundry.ribbon.v _) (P.out.sys.toOp _ p))

def Shares (f : Bank P m z) (p : DomainLog P m z) : Prop :=
  ∃ charts : I → W.book.Chart, ∃ spine : Storage P m z charts,
    (∀ i, P.seat.dress.direct.close (charts i) (spine i) = f i) ∧
    Tendsto (fun i : Log I => rdist
      (P.turn.op (spine i.1))
      (P.out.sys.op.ten.lcyl (W.M.bat (charts i.1)) (film P m z i.1 (p i))))
      (timing U).f (𝓝 0)

abbrev neg (x : (radio P m z).Domain) : Bank P m z :=
  fun i =>
    let s := (radio P m z i).shot
    s.port.tag (s.feed.pull (x i))

end Stamp

open Stamp

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

/-- The sticker kernel is the arithmetic mask. -/
def Accrues (Ω : Plaque S) (k : ((radio P m z).table U).Result) : Prop :=
  ∃ x, ((radio P m z).table U).vote x = k ∧
    ∃ p, Earned P t θ j U m z Ω p ∧ Shares P U m z (neg P m z x) p

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
