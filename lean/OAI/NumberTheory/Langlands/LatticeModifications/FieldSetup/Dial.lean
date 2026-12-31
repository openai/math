module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.PaletteDefs
public import OAI.NumberTheory.Langlands.FieldSetup

/-!
# Clocks and calibration offsets

Folded unless used on absolute-time data. Extra expansion is used by
a worker variant for relative scalar maneuvers. It is inserted strictly
inside the interval reading a panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]

@[ext]
structure Dial (S : FieldSetup F) where
  color : S.clock.Color
  extra : S.clock.Panel → ℝ
  power : S.clock.Panel → ℕ

variable (S : FieldSetup F)

/-- Extra scalar maneuver size. -/
def extraExp : ℕ := 10 * (1 + Fintype.card S.clock.Jump)

def dial (t : S.clock.Color) (v : S.clock.Variant) : S.Dial :=
  let color := S.clock.variantColor t v
  match S.clock.variantScalar t v with
  | none => ⟨color, fun i ↦ color (S.clock.onset i), 0⟩
  | some (i, r) =>
    ⟨color, fun j ↦ if i = j then r else color (S.clock.onset j),
      fun j ↦ if i = j then S.extraExp else 0⟩

variable {S}

/-- Compensation shutter time, common to all summands and never recut
(except as part of translating the entire trajectory). -/
def shutter : ℝ := -1

namespace Dial

variable (d : S.Dial)

def t₁ (i : S.Leg) : ℝ := d.color (S.clock.onset (.inl i))
def t₂ (i : S.Leg) : ℝ := d.color ⟨.inl i, (2 : Fin 5)⟩
def t₃ (i : S.Leg) : ℝ := d.color ⟨.inl i, (3 : Fin 5)⟩

def a₁ (i : S.clock.Aux) : ℝ := d.color (S.clock.onset (.inr i))
def a₂ (i : S.clock.Aux) : ℝ := d.color ⟨.inr i, (1 : Fin 2)⟩

/-- Total scalar power added at this leg. -/
def total (i : S.Leg) : ℕ := 2 + d.power (.inl i)

/-- Jump times in the standard component. -/
def std (step : S.Leg → Step S.n S.Emb) (i : S.Leg) : ℝ :=
  if (step i).down then d.t₃ i else d.t₁ i

/-- Jump times in the dual component. -/
def dual (step : S.Leg → Step S.n S.Emb) (i : S.Leg) : ℝ :=
  if (step i).down then d.t₁ i else d.t₃ i

def bias (step : S.Leg → Step S.n S.Emb) : ℝ :=
  ∑ i, (step i).charge * d.t₁ i

def extraR (i : S.clock.Panel) : ℝ := d.power i * (d.extra i - shutter)

def mainR : ℝ :=
  (∑ i, ((d.t₂ i - shutter) + (d.t₃ i - shutter) + d.extraR (.inl i))) +
    (∑ i, (d.t₁ i - d.t₃ i)) / Fintype.card S.Main

def auxR (i : S.clock.Aux) : ℝ :=
  (d.a₂ i - shutter) + d.extraR (.inr i) +
    (d.a₁ i - d.a₂ i) / Fintype.card (S.Idx (some i))

end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
