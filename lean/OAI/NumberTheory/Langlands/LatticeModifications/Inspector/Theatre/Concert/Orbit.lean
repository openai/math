module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Concert
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Horoscope

/-!
# Joint assay comes with literal generation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

namespace Theatre

variable {g : Rise l Unit} {α : Type} [Fintype α]
  (T : Theatre h U y) (G : Legend.Patch l) (a : α → District g)
  (rate : α → ℚ) (o : α → Ribbon m.outpost S)

variable [Serre.Available.{0}] {T G a rate o} {x : Qty} {z : ℚ}

lemma Concert.almanac (q : T.Concert G a rate o) (hz : 0 < z)
    (f : T.Festival G a rate o z x) :
    T.Almanac G a rate o x z where
  toSeasoned := q.toSeasoned
  receipts i := (q.spring i).receipts
  shown := f.shown
  live i :=
    let ⟨_,p,l⟩ := f.live i
    Moray.live_up l p.2.le
  rates i := (q.spring i).pos.le
  pos := hz

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
