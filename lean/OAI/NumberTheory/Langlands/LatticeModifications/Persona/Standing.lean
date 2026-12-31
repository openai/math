module

public import OAI.NumberTheory.Langlands.LatticeModifications.ATRPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Weathered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter

/-!
# Standing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}

variable [Serre.Available.{0}]

/-- A Weathered station with Charter at all tasks with positive aperture and mask volume.
A hypothesis enabling payouts here; see `StagePass.applause` for obtaining it.
For example,
`TerminalAuth` doesn't assert the payout for Weathered years with only unit-range Charter. -/
structure Persona.Standing (a : Persona b y) (D : Domain S.clock) (o : Thermo a.twin) :
    Prop where
  weathered : a.Weathered D o
  positive_charter (τ : Mountain.Task (Worth.Mask S)) : 0 < τ.a → 0 < Worth.mass τ.mask τ.mask →
    o.Charter b.run.buttons (fun _ => S.clock.totalDim) (a.grant τ) τ

lemma Persona.Standing.charter {a : Persona b y} {D : Domain S.clock} {o : Thermo a.twin}
    (h : a.Standing D o) (τ : Mountain.Task (Worth.Mask S)) (t : τ.Priced S) :
    o.Charter b.run.buttons (fun _ => S.clock.totalDim) (a.grant τ) τ :=
  h.positive_charter τ t.1.1 t.2

end OAI.NumberTheory.Langlands.LatticeModifications
