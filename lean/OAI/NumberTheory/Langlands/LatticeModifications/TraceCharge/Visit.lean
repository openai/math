module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SlotReady.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Census

/-! # The setting of an observation at the actual donor

* `Siting`: a unary slot of a viable appointment.
* `Visit`: also picks hardware and width.
* `Caliber`: β, depth and epoch for earning. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

/-- Qualification in the chamber, before picking hardware or center. -/
structure Siting (W : Palace S) where
  P : Pulp W
  g : Rise P.l Unit
  G : Face
  j : ℕ
  K : Set S.clock.Color
  ready : SlotReady P g G j K

/-- Hardware at a slot: a deck and solution, actual width and statutory warranty. -/
structure Visit (s : Siting W) where
  deck : Deck Rush.frame
  m : (s.P.script.theme Rush.Index).Records
  H : ℝ
  wide : 1 ≤ H
  act : s.P.ActDeck s.G deck m (fun _ => H)
  wa : s.P.act.Warranty W.shop s.P.l (W.fleet s.P.p)

section

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit]
variable {p : Nat.Primes} {l : S.Scope p}

/-- Geometry for wages: all tags β, caliber and accepted crown. -/
structure Caliber (g : Rise l Unit) (c : Census) where
  d : Diadem g
  k : Crown d
  cut : Cutglass d
  accept : c.accept k

end

/-- Can deploy caliber (independent of siting at the donor), warranty,
and a visit at any aperture ≥ 1. -/
structure Deployment (W : Palace S) (c : Census) : Prop where
  equip (A : Donor W) {g : Rise A.l Unit} (o : g.Ordinary) (a : ℕ) :
    ∃ k : Caliber g c, a ≤ k.d.floor
  warrant (A : Donor W) : A.act.Warranty W.shop A.l (W.fleet A.p)
  visit (s : Siting W) (H : ℝ) : 1 ≤ H → ∃ v : Visit s, v.H = H

lemma Deployment.slit {c : Census} (d : Deployment W c)
    (s : Siting W) (δ : ℝ) : ∃ v : Visit s, δ ≤ v.H := by
  obtain ⟨v, h⟩ := d.visit s (max 1 δ) (le_max_left ..)
  exact ⟨v, h ▸ le_max_right ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

