module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Cover
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Concert

/-!
# Credits for ordinary Inspector scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Emolument Filigree Inspector Inspector.Theatre

set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {T : Theatre h U y} {e : T.Exposure} {G : Legend.Patch l} {g : Rise l Unit}

theorem credited_booth (bd : Ingress.Border G H)
    (sea : T.Seasoned G) (q : Booth e G) :
    let v := e.vigil q.P
    VenueReady v ∧ ∀ {r}, v.G.O.Valid r → Chargeable v (mask v r) := by
  obtain ⟨_, pay⟩ := sea.payroll e
  exact credited_cover _ bd pay q.palette q.pay

variable [Serre.Available.{0}] {z : ℚ}

theorem credited_show (bd : Ingress.Border G H)
    {a : District g} {rate o}
    (spring : T.Spring G a rate o)
    (hz : 0 ≤ z) (q : Show G a) (e : T.Exposure) (n : ℕ+) :
    let v := e.showV q
    VenueReady v ∧ Chargeable v (mask v (q.fee z n)) := by
  have ok := spring.agrees e q
  have c := credited_booth bd spring.toSeasoned ok.booth
  exact ⟨c.1, c.2 (ok.valid hz n)⟩

theorem credited_scores (bd : Ingress.Border G H)
    {α : Type} [Fintype α] {a : α → District g} {rate o}
    (c : T.Concert G a rate o) (hz : 0 ≤ z)
    (q : Inspector.Theatre.Score e G a z) (n : ℕ+) :
    VenueReady q.vigil ∧ Chargeable q.vigil (q.prices n) := by
  have ready : VenueReady q.vigil := (credited_booth bd c.toSeasoned q.toBooth).1
  let u : α → Mask q.vigil := fun k => (q.piece k).prices n
  refine ⟨ready, Chargeable.maximum u ready ?_⟩
  intro k
  exact (credited_show bd (c.spring k) hz (q.piece k).toShow e n).2

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
