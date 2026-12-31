module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Legation: annual confirmation of keys and exact plans

The input for the year-by-year quote lemmas.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

/-- The annual quotes at a horizontal-release/actual pair go together. -/
structure Together (P : Pulp W) (m : P.seat.script.Record) (n : P.script.Record) : Prop where
  left : m.Sound
  right : n.Sound
  tray : m.tray = n.tray
  plan : ∀ w, w ⊆ m.tray.sigils → P.turn (m.plan w) = n.plan w

structure Certified (P : Pulp W) : Prop where
  shop : W.foundry.Ready
  seat : W.hall.Keyed (W.hall.look P.seat.dress)
  post (w) : W.hall.Keyed (P.post w)
  left {I : Type} {U : UFrame I} {g} {d : Deck U} {m} :
    P.RankDeck g d m → ∀ᶠ i in U.f, (m i).Sound
  right {I : Type} {U : UFrame I} {g} {d : Deck U} {n w} :
    P.ActDeck g d n w → ∀ᶠ i in U.f, (n i).Sound
  together {I : Type} {U : UFrame I} {g} {d : Deck U} {m n w} :
    P.RankDeck g d m → P.ActDeck g d n w → (P.cable (.id U)).Goes d m n →
      ∀ᶠ i in U.f, P.Together (m i) (n i)

variable [W.Equipped] [W.Installed] [Desk W]

theorem certified (P : Pulp W) (v : P.Viable) : P.Certified where
  shop := W.foundryReady
  seat := ((W.silk_actual _ _).of_emb P.turn).keyed _
  post := W.poster_keyed _ _
  left h := (h.age v.duty.toAwake).sound
  right h := (h.age v.toFits v.duty.warm).sound
  together hm hn goes := by
    filter_upwards [hm.ok.tray, hn.ok.tray, (hm.age v.duty.toAwake).sound,
      (hn.age v.toFits v.duty.warm).sound, P.literal goes] with i em en m n cash
    exact ⟨m, n, em.trans en.symm, fun w h => cash w (em ▸ h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
