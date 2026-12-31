module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Dial
public import OAI.NumberTheory.Langlands.DoorWindow

/-!
# The actual horizontal look

All widths at a venue: this is the *same* family of years (and
buttons) that the actual width analysis assembles into its film.

This file also fixes the horizontal hall seed/test regions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

abbrev Warehouse.hall (W : Warehouse S) : Hallway W.M W.foundry :=
  ⟨W.seed, W.test, W.shop⟩

namespace Palace

variable (W : Palace S) (p : Nat.Primes) (e : (W.B.prime p).Eval)

/-- Use the full foreground issuer at the venue. -/
abbrev windowIssuer :=
  (W.venue p e).fullIssuer (W.brightAll p e).full

/-- The width palette of the actual actor as seen by horizontal ingress.
Widths are reals with the usual arbitrary defaults. -/
@[instance_reducible] def poster (w : ℝ) :
    Look W.M (W.act p e).outpost.sys where
  y := (W.windowIssuer p e).tailor
  v := Cloud.normalize w
  shine := (W.windowIssuer p e).shine (W.knobAll p e) (Cloud.normalize w)

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
