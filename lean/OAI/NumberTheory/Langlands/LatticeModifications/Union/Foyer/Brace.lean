module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# Activated piecewise prescription: inputs

Trace, arithmetic reading through one Actual wage site.

* A `Foyer`: the actual site, fixed for the whole measurement (including all
  plaques and all yaw). We use a big scalar window H; later cut this by
  scalar actions inside the year and inside the same venue.
* A `Brace`: a family of approved plaques, with a single *bare* pantry
  through which they can be compared simultaneously. Requires compatibility
  (on tolls). No joint approval needed.
* These are low-level activation ingredients; chamber and wage qualifications
  are separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

/-- Passive data for an ActDeck at a unary slot. -/
structure Foyer (P : Pulp W) (I : Type) where
  wa : P.act.Warranty W.shop P.l (W.fleet P.p)
  U : UFrame I
  deck : Deck U
  G : Face
  m : (P.script.theme I).Records
  H : ℝ

namespace Foyer
variable (s : Foyer P I)

abbrev width : I → ℝ := fun _ => s.H

/-- The site, a face and a family are ready for a joint record.
Toll compatibility via the common bare pantry in this ordinary slot. -/
structure Brace (D : Daylight S) (r : Reservoir) (K : Set S.clock.Color) (j : ℕ)
    {g : Rise P.l Unit} (bare : Pantry g) (M : ι → Pantry g)
    (v : ι → S.FanMap) (o : ι → Ribbon P.out S) : Prop where
  viable : P.Viable
  wide : 1 ≤ s.H
  act : P.ActDeck s.G s.deck s.m s.width
  gate : bare.Gate r K P.t s.G j
  clear i : (M i).Clear D r K P.t s.G j (v i) (o i)
  disjoint : Pairwise fun i i' => Disjoint ((v i).coin P.l) ((v i').coin P.l)
  toll i (z : ℝ) : 0 < z → (M i).L.toll (v i) z ≤ bare.L.toll (v i) z

abbrev years := s.wa.plate.film.years s.width

abbrev buttons := s.wa.plate.buttons s.width

abbrev lamps := s.years.lamp s.m

abbrev station := s.m.station s.U s.G

/-- The standard torch. No assertion about e.g. yaw pricing. -/
abbrev torch (o : Ribbon P.out S) : XP.Narrow s.years :=
  s.wa.narrow s.width (fun _ => o)

/-- Full plate at yaw y from this ribbon. -/
abbrev badge (o : Ribbon P.out S) (y : ℚ) : Plate s.lamps :=
  XP.brow (s.torch o) s.m y

variable [Serre.Available.{0}]

abbrev scene := s.years.scene s.U s.G s.m

abbrev seed := s.scene.seed.Obj

abbrev V (c : Seal.Mode) := s.years.venue s.U c s.G s.m

abbrev ord (c : Seal.Mode) (w : s.seed) : (s.V c).C.Obj := (s.scene.gen c).obj w

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
