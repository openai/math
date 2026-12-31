module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# E1 pencil measurement, syntax

We can use even evaluations over nonequivalent enhanced coefficients,
or recover through gauges.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

/-- Reading a mint in abelian coefficients. -/
structure Measure (H : Heart) where
  K : Ac.{0}
  [abel : Abel K]
  [measured : Measured K]
  loc : AF H.C K
  scale : loc.Scales 1
  Y : Mint H
  good : Y.Good 1
  cash : AF Y.metal.heart K
  balance : AI (Y.lift.seq cash) loc
  zeroth : Y.metal.price.Zeroth ((Y.metal.price.coh (-1/2)).seq cash)

attribute [instance] Measure.abel Measure.measured

namespace Measure

variable {H : Heart} (a : Measure H)

abbrev h0 := (a.Y.metal.price.coh (-1/2)).seq a.cash

abbrev settle : AI (a.Y.rise.seq a.h0) a.loc :=
  ((((a.Y.metal.price.heartCoh (-1/2)).post a.cash).symm).pre a.Y.lift).trans a.balance

/-- Recover gauges: take this followed by pre. -/
abbrev paid {Y : Mint H} (y : Y.Tails) : Measure H where
  K := H.C
  loc := AF.id _
  scale := AF.scales_id _
  Y := Y
  good := y.toGood
  cash := Y.pay
  balance := y.bal.symm
  zeroth := y.zeroth

abbrev pre {G : Heart} {v : AF G.C H.C} (s : v.Scales 1) : Measure G where
  K := a.K
  loc := v.seq a.loc
  scale := s.seq_one a.scale
  Y := a.Y.withView v
  good := a.good.withView s
  cash := a.cash
  balance := a.balance.pre v
  zeroth := a.zeroth

abbrev metal {Y : Mint H} (y : Y.Good 1) : Measure H where
  K := Y.metal.heart
  measured := y.metal.integral.iMeasured
  loc := Y.lift
  scale :=
    letI := y.metal.integral.iMeasured
    ⟨y.exact, fun X => (y.metal.integral.iMeasured_length _).trans (y.mass X), zero_le_one⟩
  Y := Y
  good := y
  cash := AF.id _
  balance := AI.refl _
  zeroth := y.metal.integral.iMeasured_zeroth

end Measure

variable {ι : Type} {L : Lab ι}

/-- A chosen measurement at a destination (authenticity separately). -/
structure Endpoint (V : L.Venue) (H : Heart) extends Mail V, Measure H where
  shows ⦃z⦄ : z ∈ L.tube → send.Shows (V.P.price z) (room.P.price z) 1
  test : Test ι
  view : room.C ⟶ test.Rep Y.metal.C

namespace Endpoint

variable {V : L.Venue} {H : Heart} (e : Endpoint V H)

abbrev j := acFunctor e.send.h

abbrev seen (p : e.test.Packet) :=
  e.view.h ⋙ (e.test.atPacket e.Y.metal.C p).h

abbrev Γ (p : e.test.Packet) : AF e.room.C.triCat.ac e.K :=
  (acFunctor (e.seen p)).seq e.toMeasure.h0

def beam {p q : e.test.Packet} (u : p ⟶ q) : AT (e.Γ p) (e.Γ q) where
  app X := e.toMeasure.h0.map (((e.test.observe _).obj (e.view.h.obj X)).map u)
  natural {X Y} f := by
    change e.toMeasure.h0.map _ ≫ₐ _ = _ ≫ₐ e.toMeasure.h0.map _
    erw [← AF.map_seq, ← AF.map_seq]
    exact congrArg e.toMeasure.h0.map (((e.test.observe _).map (e.view.h.map f)).naturality u).symm

end Endpoint

variable [Db.Law]

abbrev gauge (U : Studio ι) (L : Lab ι) (m : Seal.Mode) : U.Gauge L m U.heart :=
  ⟨AF.id _, U.heart.coin⟩

variable {σ : Type} [Finite σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

open Probe

/-- A comparison on a given pair of pencils. -/
structure Compare (U : Studio ι) {m : Seal.Mode}
    (e : Endpoint ((U.stage L).sec m) U.heart)
    (p : U.test.Pencil d s) (q : e.test.Pencil d s) where
  read (t) : AI (((gauge U L m).Γ (p.f.obj t)).seq e.loc)
    (e.j.seq (e.Γ (q.f.obj t)))
  beam {t u} (f : t ⟶ u) (X) :
    ((read t).app X).hom ≫ₐ (e.beam (q.f.map f)).app (e.j X) =
    e.loc.map (((gauge U L m).beam (p.f.map f)).app X) ≫ₐ ((read u).app X).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
