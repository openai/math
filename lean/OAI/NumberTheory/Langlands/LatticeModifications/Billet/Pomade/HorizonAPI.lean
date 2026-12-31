module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Static
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Dawn

/-!
Issuing shared stamps across covered appointments.

This is an interface file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Billet.Pomade

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}

variable {R : Type} {L : Lineup W R} {m : L.Seal}

structure Book (e : Exhibit L m) (D : Daylight S) (r : Reservoir) (c : Census)
    (b : e.Tokens) (Y : L.Caches) : Prop where
  stock (d) : (e.salon b Y d).Stock r
  bills {q h X} : Test e q h X →
    ∀ v : S.FanMap, v.front ⊆ e.market →
      ∃ (M : Type) (A : ∀ d, Coffer (L.g d) M)
        (s : Silverware L.seat M),
        e.Typed v A ∧
        ∀ (d : R) {f j K}, f ⊆ h → Cove (L.g d) K (L.t X d) f j →
          ∀ {I : Type} {U : UFrame I} {k : Deck U}, (k.Nonempty → q.Covers k) →
            ((L.pack h X).pulp d).Dawn D r c
              (e.salon b Y d).pantry K f j v (A d) s k

structure Service (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  issue {R : Type} {L : Lineup W R} {m} (e : Exhibit L m) :
    L.Ready → e.Good → ∀ b : e.Tokens, e.Fundable r b →
      Book e D r c b e.stockpile

end Billet.Pomade

end OAI.NumberTheory.Langlands.LatticeModifications
