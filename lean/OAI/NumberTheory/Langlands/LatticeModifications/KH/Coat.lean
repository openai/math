module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine

/-!
# Point-stamp shining criterion

Companion to Kiosk. Each eligible ribbon of arithmetic point stamps
(from a fixed fleck at the activation) is honoured with movement, even
when the deck appointment is at batch zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filter

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

def Coat (D : Daylight S) (h : m.Warranty s l H) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} (v : Stay h.plate U y)
    {j : ℕ} {φ : Fleck (fun i => (v.T i).venue) j}
    {a : ℚ} {e : I → ℝ} (r : I → Ribbon m.outpost S),
    Morning D U v.T v.g φ a → (∀ᶠ i in U.f, 1 ≤ e i) →
    (∀ i w, r i 0 w = ⊥) →
    (∀ {x b A p}, XP.Live v.g a x b → 0 < b → Tier v.d v.g 0 x A p →
      WaxYears v.d v.T φ b (fun i => r i b (glyph v.d A i))) →
    ∀ n, Podium.Shine n (h.narrow e r) U v.g a v.r S.clock.totalDim
      (fun _ b => φ.blot.rent b)

end OAI.NumberTheory.Langlands.LatticeModifications.KH
