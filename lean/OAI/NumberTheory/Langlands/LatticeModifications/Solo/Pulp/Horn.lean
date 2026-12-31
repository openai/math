module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive

/-!
# A point-punch permit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply KH Solo Filter
open scoped _root_.Topology

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S}


namespace Solo.Pulp

/-- Point credentials on all decks of the appointment. -/
structure Horn (P : Pulp W) (D : Daylight S) (f : Face) (j : ℕ) (a : ℚ)
    (o : W.bg.Opals S P.seat.sys) : Prop where
  zero w : o 0 w = ⊥
  wax : ∃ z : Blot S, ∀ {I : Type} {U : UFrame I} {d : Deck U},
    d.Under P.face → d.Covers f →
    ∃ φ : Fleck (fun _ : I => P.t.venue) j,
      φ.blot = z ∧ Morning D U (fun _ => P.t) f φ a ∧
      ∀ {x b A m}, XP.Live f a x b → 0 < b → Tier d f 0 x A m →
        WaxYears (o := P.out) d (fun _ => P.t) φ b
          (fun i => o.visit P.turn b (glyph d A i))

end Solo.Pulp


end OAI.NumberTheory.Langlands.LatticeModifications
