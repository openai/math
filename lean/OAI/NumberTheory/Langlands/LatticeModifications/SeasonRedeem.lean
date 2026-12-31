module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Coinage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RimLaw.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vacancy
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Decoder

/-!
# Redeeming foreign currency

Table level: two tickets for Core, one for each Y component.
Station level: `Capsule` gives issuance.
We can also use `LocalMarket.uniform` to process `Decode`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

open DG Pair Illum Exchange Borealis Glacier Currency
open scoped Ac

namespace Permafrost.Table

open Emission Supply PIT
open _root_.MeasureTheory

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l₀ : S.Scope p} {g₀ : Rise l₀ Unit}
    {I : Type} {U : UFrame I} {f : Starlight}
    [Serre.Available.{0}] [Db.Law]

variable {T : Table g₀ f U} {H : T.Sky} {e : Spool f U}

private theorem backing (h : H.Issued) (x : T.X e) (y : T.Y e) (u : T.XP e H.x) :
    Ledger.Backing x.venue.batch y.venue.batch u.venue.batch
      (T.pair x y).swap.batch (T.pairX u y).batch where
  good := ⟨_, (h.plays x y).swap.batch, (h.playsX u y).batch⟩

variable {x : T.X e} {y : T.Y e} {u : T.XP e H.x}
    {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]
    {t : Tax R (f.A U)} {s : Pocketlet (U.store fun _ => f.T) (f.zone U)}
    {l : T.Till x y u t s}

private theorem charge (z) (lit : l.LitY z) : IsCharge z := by
  obtain ⟨_, _, _, q⟩ := lit
  exact q.range.1

variable [AlphaLaw] [RimLaw] {χ : x.hall.cat → ℂ} {v : ℝ}

private theorem ticket {z q} (h : H.Issued) (engraved : T.Engraved x y u l)
    (earns : Earns H.x.k U T.F T.a T.recd T.c T.m v χ q)
    (hx : l.LitX (cr χ)) (hy : l.LitY z) :
    l.Ticket (T.pair x y).swap.batch (T.game u y z (-v) q).batch (cr χ) where
  backing := backing h x y u
  valid := engraved.valid
  continues := AlphaLaw.continues h u y engraved.anchors
  left := hx
  right := hy
  normal := by
    obtain ⟨g, fits, lh, rh⟩ := engraved.cameo
    obtain ⟨o, rfl, ho⟩ := RimLaw.issue g h.backedX fits
    have transit : Glacier.Change x u y (T.pair x y) (T.pairX u y) :=
      fun _ _ σ j Ω => (h.pullX x y u j σ Ω).symm
    obtain ⟨b, p, r, w, ov, sync, pick, bound, wage, gain⟩ :=
      silver transit earns ho
    rw [← Deal.swap_batch] at ov
    refine ⟨_, b, p, r, w, ov, sync, fun i => ?_, fun i => ?_, bound, wage, gain⟩
    · obtain ⟨k, eq⟩ := pick i
      rw [eq]
      exact rh k
    · obtain ⟨k, eq⟩ := ov.within i
      rw [eq]
      exact lh k

variable [TensorMeasured R] [LedgerAPI.{1,1}] [CoreLaw]
  [XP.Service] [Lab.BookLaw] [SealLaw] [Polar]

private theorem ink (h : H.Issued) (engraved : T.Engraved x y u l)
    {ψ : y.hall.cat → ℂ} (hv : v ≠ 0)
    (maker : Maker H.x.k U T.F T.a T.recd T.c T.m v χ)
    (hx : l.LitX (cr χ))
    (hre : l.LitY (cr ψ)) (him : l.LitY (ci ψ))
    (fee : Thrift y.O.venue.P T.m (cr ψ))
    (fee' : Thrift y.O.venue.P T.m (ci ψ))
    {Ω L} (reads : H.Forecast y ψ (-v) Ω L) :
    l.ordinary.ink l.bank Ω χ ψ =
      T.rates.κ * ∫ g in Ω, L g ∂(Offset.Haar S.n K S.b) := by
  obtain ⟨q, earns⟩ := pale h.backedX u h.inert h.pos.ne' maker
  refine Ledger.exchangeInk
    ⟨_, earns.corridor h hv u reads Complex.reCLM (charge _ hre) (thrift_sponsor y _ fee),
      ticket h engraved earns hx hre, rfl⟩
    ⟨_, earns.corridor h hv u reads Complex.imCLM (charge _ him) (thrift_sponsor y _ fee'),
      ticket h engraved earns hx him, rfl⟩
    (funext earns.wage) (Jordan.integrableOn reads.cts)

end Permafrost.Table

namespace Plaza

open ArithmeticIntersections Arith Supply Solo Permafrost

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {r : Wall.Reservoir} {D : Daylight S}

public theorem redeem [AlphaLaw] [RimLaw] [LedgerAPI.{1,1}] [CoreLaw]
    [XP.Service] [Lab.BookLaw] [SealLaw] [Polar]
    (kiosk : Capsule W r D) (market : LocalMarket W r D)
    {cns} (port : Port W D r cns) :
    Foreign W r D := by
  intro I U H C c serves up p clear
  have both := serves.toSite.vacancy port false
  have h := kiosk.issued H c C p serves clear both up
  refine ⟨h, ?_, ?_, ?_⟩
  · intro χ maker
    obtain ⟨e⟩ := h.spool
    obtain ⟨u⟩ := h.xp e
    obtain ⟨_, earns⟩ := pale h.backedX u h.inert h.pos.ne' maker
    exact funext earns.wage
  · intro e x y u R _ _ _ _ t s l valid
    exact LedgerAPI.accounts (Table.backing h x y u) valid
  · intro _ e x y u R _ _ _ _ t s l χ ψ maker eng lit re im fee fee' Ω L reader yes E ae
    have ch := Table.charge (H := H.sky c C D r p) (l := l)
    have bound := market.uniform serves up clear both y (ch _ re) (ch _ im) fee fee'
    exact rebill H.P.l ae (Table.ink h eng H.factor_pos.ne' maker lit re im fee fee'
      ((reader.reads bound).forecast yes))

end Plaza

end OAI.NumberTheory.Langlands.LatticeModifications
