module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Activation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season

/-!
# Activation at the Pair venue

K card. Fixed station, variant with crop `C`.
Orientation Y × X on the nose.
Spell out a readiness credential, used at **all** Eyes.

* `kReady`: build that credential from Day ingredients.
* Movement from `dealAt` kernels to Pearls:
  `peer` (also `left`, `right`),
  `repack` (direct reading).
* At **any** such endpoint,
  `stencil`, `read`, `cost`; `through` summary.
  `qualified` and other credentials to invoke PK.
* Supply of those movements:
  `deckY` and `spun` thus `literalY`;
  `sunY` and `peerY`. Likewise X.
* For battery exposures and for unary readings
  see separate modules; not wrapped here.

Standing foundations: as Day contexts, also `Db.Law`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Supply Solo Stay Issued Anchor Pair Illum DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [Db.Law]
  {W : Palace S} {I : Type} {U : UFrame I}
  {H : Station W U} {D : Daylight S} {r : Wall.Reservoir}
  {C : Worth.Patch S} {c : Seal.Mode}

open _root_.Filter

section Sun

omit [VelocityKit] [Db.Law]

variable {F : Face} (h : H.recd.decks (U := U) {H.i.card} F) {w} (hw : F.White w)

/-- A specific choice: the last lane's batch 5, role 1. -/
def sunHigh : SunHigh H.star U F H.recd c w 0 :=
  let o := h.leading
  sunWith o hw (o.drawer (.const o.1 5) (.const o.1 1) (.of_forall fun _ => by
    change 1 % 4 = 1
    rfl))

theorem sunHigh_bag (i : I) : (sunHigh (c := c) h hw).bag i =
    (H.recd.roster.lane i).bar 5 1 0 w :=
  rfl

end Sun

/-- Credentials for reading the contact kernels. -/
structure KReady (H : Station W U) (D : Daylight S) (r : Wall.Reservoir)
    (C : Worth.Patch S) (c : Seal.Mode) : Prop where
  serves : H.Serves D r C
  qualified : Qualified H.t H.θ 1 D {H.i.card} H.recd
  vouches : H.P.Vouches H.t H.θ 1 U {H.i.card} H.recd H.r C
  inert : H.star.W.Inert
  good {e : H.spool} (Y : H.Y c e) (X : H.X c e) : (H.dealAt C.area Y X).Good H.bank
  sprint : SprintKit
  printed : Lander.PrintedKit
  step : Stock.StepLaw
  equinox : EquinoxLaw

/-- Via Day fields and Station credentials. -/
theorem kReady [SprintKit] [Lander.PrintedKit] [Stock.StepLaw] [EquinoxLaw]
    (s : H.Serves D r C) (t : H.Twinkle c C.area)
    (cert : H.p.Certified) (inert : H.star.W.Inert)
    (a : Aura.Glow W D)
    (v : H.P.Vouches H.t H.θ 1 U {H.i.card} H.recd H.r C) :
    H.KReady D r C c :=
  ⟨s, ⟨s.toSite.scene, s.toSite.rank, cert, a⟩, v, inert, fun y x => (t.plays y x).good,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

namespace KReady

variable (q : H.KReady D r C c)
include q

theorem spun : H.P.Spun H.θ U H.recd := q.serves.bond.ready

theorem deck : H.recd.decks (U := U) {H.i.card} H.θ.pair.face :=
  ⟨q.qualified.rank.under.valid, q.qualified.rank.under.nonempty, q.qualified.rank.covers,
    q.qualified.rank.ok.tray⟩

variable {e : H.spool}

section Y

variable {Y : H.Y c e} {i : Y.Eye}

theorem deckY : H.recd.decks (U := U) {H.i.card} H.G :=
  q.deck.subface Finset.subset_union_left

abbrev literalY (s : StepEye (f := H.star) i) : Literal (f := H.star) i :=
  s.literal q.spun.l q.deckY

theorem sunY {w} (h : H.G.White w) :
    Nonempty (SunHigh H.star U H.G H.recd c w 0) :=
  sun_supply q.spun.l h

theorem peerY {i' : Y.Eye} (h : i.w = i'.w) : Nonempty (Y.finder.Peers i i') := by
  let := q.equinox
  obtain ⟨_, g⟩ := q.spun.l.age
  exact EquinoxLaw.peers g _ _ _ h

theorem passY (i : Y.Eye) : Nonempty (Pass Y.finder i) := by
  obtain ⟨s⟩ := q.sunY i.ok.live
  let v : Y.scope.Allows i.w 0 := ⟨i.ok.live, i.ok.sel⟩
  obtain ⟨p⟩ := q.peerY (i := i) (i' := sun_eye v s.toSunlet) rfl
  exact ⟨⟨sun_eye v s.toSunlet, rfl, p, q.literalY (Y := Y) (s.stepEye v)⟩⟩

end Y

section X

variable {X : H.X c e} {i : X.Eye}

theorem deckX : H.recd.decks (U := U) {H.i.card} H.F :=
  q.deck.subface Finset.subset_union_right

abbrev literalX (s : StepEye (f := H.star) i) : Literal (f := H.star) i :=
  s.literal q.spun.r q.deckX

theorem sunX {w} (h : H.F.White w) :
    Nonempty (SunHigh H.star U H.F H.recd c w 0) :=
  sun_supply q.spun.r h

theorem peerX {i' : X.Eye} (h : i.w = i'.w) : Nonempty (X.finder.Peers i i') := by
  let := q.equinox
  obtain ⟨_, g⟩ := q.spun.r.age
  exact EquinoxLaw.peers g _ _ _ h

theorem passX (i : X.Eye) : Nonempty (Pass X.finder i) := by
  obtain ⟨s⟩ := q.sunX i.ok.live
  let v : X.scope.Allows i.w 0 := ⟨i.ok.live, i.ok.sel⟩
  obtain ⟨p⟩ := q.peerX (i := i) (i' := sun_eye v s.toSunlet) rfl
  exact ⟨⟨sun_eye v s.toSunlet, rfl, p, q.literalX (X := X) (s.stepEye v)⟩⟩

end X

variable {Y : H.Y c e} {X : H.X c e}
  {i i' : Y.Eye} {j j' : X.Eye}

theorem left (s : Y.finder.Peers i i') (Ω) :
    ReadsLeft e.toEcho.A s.changeWire
      ((H.dealAt C.area Y X).ker i j Ω) ((H.dealAt C.area Y X).ker i' j Ω) :=
  peer_left (q.good Y X) s Ω

theorem right (t : X.finder.Peers j j') (Ω) :
    ReadsRight e.toEcho.A t.changeWire
      ((H.dealAt C.area Y X).ker i j Ω) ((H.dealAt C.area Y X).ker i j' Ω) :=
  peer_right (q.good Y X) t Ω

theorem peer (s : Y.finder.Peers i i') (t : X.finder.Peers j j') (Ω) :
    ReadThrough e.toEcho s.changeWire t.changeWire
      ((H.dealAt C.area Y X).ker i j Ω) ((H.dealAt C.area Y X).ker i' j' Ω) :=
  .peers (q.good Y X) s t Ω

theorem repack (u : Literal (f := H.star) i) (v : Literal (f := H.star) j) (Ω) :
    ReadThrough e.toEcho
      ((H.star.see U).iso (u.wire Y.finder)) ((H.star.see U).iso (v.wire X.finder))
      ((H.dealAt C.area Y X).ker i j Ω) (u.endpoint.cut v.endpoint H.r Ω) :=
  .at_pearls q.spun q.inert q.serves.bond.good
    (u.sound Y.finder q.spun.l) (v.sound X.finder q.spun.r)
    (chamber q.spun.good i.ok.sel j.ok.sel) e.toEcho Ω

open Stamp _root_.Filter

section Pearls

variable (y : Pearl H.star U H.recd H.G) (x : Pearl H.star U H.recd H.F)

/-- Arithmetic reading at the endpoint. -/
structure Arithmetic : Prop where
  high : H.σ.Wide (y.fare + x.fare)
  stencil (Ω) : H.P.Stencil H.t H.θ 1 U H.recd q.spun y x (C.crop Ω) (y.cut x H.r Ω)
  read {Ω p} (ok : rightSample H.t 1 q.spun y x (C.crop Ω) p) (b) :
    kernel y x b = y.cut x H.r Ω ↔ Like U (base y x H.P.turn b) (wrap q.spun y x p)
  cost (Ω) :
    len _ (y.cut x H.r Ω).quot =
      rk ((actual H.P H.t H.θ 1 H.recd (gemBuoy q.spun y x)).gift (timing U) (C.crop Ω))
        * (1 / H.P.vol^2)
  witness (Ω) : ∃ p b,
    p ≤ ceiling q.spun y x ∧ rightSample H.t 1 q.spun y x (C.crop Ω) (turned p) ∧
      kernel y x b = y.cut x H.r Ω ∧
      ∀ᶠ i in U.f, wrapped q.spun y x p i = preimages y x b i

theorem arithmetic (hi : H.σ.Wide (y.fare + x.fare)) : q.Arithmetic y x := by
  let := q.printed
  let := q.step
  let := q.sprint
  let := q.serves.attained
  have p := q.qualified.price q.spun y x
  have pos : 0 < 1 / H.P.vol^2 := one_div_pos.mpr (pow_pos H.p.vol_pos _)
  have criterion := stencil_iff_cut q.spun y x q.inert q.vouches q.serves.bond hi
  have st := fun Ω => (criterion Ω _).mpr rfl
  exact {
    high := hi
    stencil := st
    read ok b := (criterion _ _).symm.trans
      (stencil_iff_fixed q.qualified.ready q.qualified.key p ok b)
    cost Ω := gift_colength _ _ _ q.qualified.ready q.qualified.key p pos (st Ω)
    witness Ω := horizontal q.qualified.ready q.qualified.key p pos (st Ω)
  }

end Pearls

section Direct

variable (u : Literal (f := H.star) i) (v : Literal (f := H.star) j)

/-- Direct Literal reading. -/
structure Direct : Prop extends q.Arithmetic u.endpoint v.endpoint where
  move (Ω) :
    ((u.wire Y.finder).hom ⊗ₐ (v.wire X.finder).hom).push ((H.dealAt C.area Y X).ker i j Ω) =
      u.endpoint.cut v.endpoint H.r Ω
  colength_eq (Ω) :
    len _ ((H.dealAt C.area Y X).ker i j Ω).quot =
      len _ (u.endpoint.cut v.endpoint H.r Ω).quot

theorem direct : q.Direct u v where
  toArithmetic := q.arithmetic _ _ (by
    rw [u.fare, v.fare]; exact chamber q.spun.good i.ok.sel j.ok.sel)
  move Ω := (q.repack u v Ω).passive
  colength_eq Ω := (q.repack u v Ω).colength

end Direct

variable (p : Pass Y.finder i) (w : Pass X.finder j)

/-- Movement through Peer then Literal, to the arithmetic reading. -/
structure Through : Prop extends q.Direct p.literal w.literal where
  switch (Ω) :
    ReadThrough e.toEcho p.peer.changeWire w.peer.changeWire
      ((H.dealAt C.area Y X).ker i j Ω) ((H.dealAt C.area Y X).ker p.target w.target Ω)
  colength (Ω) :
    len _ ((H.dealAt C.area Y X).ker i j Ω).quot =
      len _ (p.endpoint.cut w.endpoint H.r Ω).quot

theorem through : q.Through p w where
  toDirect := q.direct _ _
  switch Ω := q.peer p.peer w.peer Ω
  colength Ω :=
    (q.peer p.peer w.peer Ω).colength.trans ((q.direct p.literal w.literal).colength_eq Ω)

end KReady
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
