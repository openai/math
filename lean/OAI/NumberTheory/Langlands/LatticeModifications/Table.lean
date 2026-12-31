module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch

/-!
# The Permafrost table of an appointed station

Station to a stationary game; single deterministic dictionary for reading
both slots and for interpreting the chamber plan. Allows measuring mask
area within a patch. Everything here is notation; readable only after checks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable (c : Seal.Mode) (C : Worth.Patch S)

/-- Dyad price rates definitionally as in `Zither.Plans.rates`. -/
abbrev table : Permafrost.Table H.g H.star U where
  rates := ⟨H.P.offset, H.θ.w, H.t.colors, H.salon.flare.toBrocade⟩
  m := H.m
  buttons := H.P.seat.dials I
  s _ := S.clock.totalDim
  recd := H.recd
  c := c
  t := H.θ.pair
  σ := H.σ
  recipe := H.recipe
  a := H.a
  area := C.area

abbrev toPulse (p : H.Pulse) : (H.table c C).Pulse :=
  ⟨p.v, H.P.seat.lights p.o I⟩

abbrev sky (D : Daylight S) (r : Reservoir) (X : H.Pulse) : (H.table c C).Sky :=
  ⟨H.toPulse c C X, fun y => ∃ p, H.Clear D r false p ∧ y = H.toPulse c C p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}

lemma Patch.area_maskAdd (C : Patch S) : Mask.Add C.area := by
  have h := Jordan.maskAdd_real (Offset.Haar S.n k S.b)
  cases C with
  | none => exact h
  | some U => exact h.inf U

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
