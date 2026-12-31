module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Twilight
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Moonrise

/-!
# Wages activate Crescent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate _root_.Filter _root_.Topology

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}
  {P : Site l y} {j : Jubilee P} {r : Cab M P} {a : Staff M}
variable [Serre.Available.{0}] {c : Census}
variable (e : j.Wages r c a)
include e

private lemma valid : j.e.Valid := e.route.outlook.revered.valid j.H.k

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

private lemma spread : Spread j r a := by
  obtain ⟨u, sold⟩ := e.pilot.sales
  intro x b live
  let v := j.arena r a.z
  let y := j.prices.pigment (qr (v.m.Q.width (v.head.label x b)))
  constructor
  · intro k
    have q := (e.pilot.engine sold).quote k live
    let m := (j.appointment r a.z u).month k
    change Duplex.Quote _ _ _ _ (m.q.W⁻¹ * (m.q.W * (u k).gross y)) at q
    have pos : 0 < m.q.W := ((e.pilot.orders sold).ground.month k).ready.window
    rw [inv_mul_cancel_left₀ pos.ne', (sold k).2.usable.gross] at q
    exact q
  · have g := e.route.barometric
    have z := (g.mount.zone live).room
    have h : j.e.O.wide y := g.wide z.1 z.pos
    have s := (valid e).usable
    rw [← s.gross]
    exact s.sound.gross_nonneg h

private lemma win : window j r a :=
  e.chest.window false j.X e.valid.x

variable [OpenWater] [HarborCore] [Teller.PierLaw] [Teller.Deposit.BillingLaw]

private lemma awards :
    Awards (j.port r a) (j.portCaller r a).fee (j.envelope r a.z) := by
  obtain ⟨u, sold⟩ := e.pilot.sales
  have eng := e.pilot.engine sold
  have h := win e
  unfold window at h
  have k := (Teller.PierLaw.window h (e.chest.daybreak false)).1
  have s := k.aboard.sail
  have w := s.ward _ _ k.fluent.heading k.regular.toRates k.regular.stretch
  exact {
    stock := (e.start.awake.basic e.valid.z).stock
    pad := le_rfl
    unary := (HarborCore.write w k.basic k.appro).laws
    reckon := HarborCore.reckon s.anchor
    high := h.honest.high
    low := h.low
    polish := eng.polish
    reckons := eng.reckon }

omit e [Serre.Available] in
theorem twilight_of : Twilight where
  crescent cov wage h :=
    crescent_of wage.start.good h wage.route (valid wage).province (win wage) (spread wage)
      cov wage.powder.warranty (awards wage)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
