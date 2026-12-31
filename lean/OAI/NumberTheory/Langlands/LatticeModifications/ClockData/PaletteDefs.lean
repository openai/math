module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Clock variants for workers

Templates for the worker variants of Paper 4. Include
* base variant;
* opposite perturbations in each single length; amplitude positive at actual jumps
  in the padded layout (the first and last jump indices on a leg are dummy);
* extra scalar expansion on the summand reading a given panel, strictly inside its
  read interval (to be compensated at the shutter). Two alternatives per panel.

As the clocks can move (Paper 5), make these rules continuous, equivariant and
chamber-preserving. See `OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette` for
properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

/-- Index of worker templates. The two Booleans index, respectively, the two signs
(true positive) and the two possible extra scalar times (true later). -/
abbrev Variant :=
  Option ((c.Jump × Bool) ⊕ (c.Panel × Bool))

/-- Lower time boundary: previous jump; at the left end, self on a leg,
or the other auxiliary jump minus the spread cap. -/
def lower (t : c.Color) (j : c.Jump) : ℝ :=
  if 0 < j.2.val then
    c.time t j.1 ⟨j.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) j.2.isLt⟩
  else
    Sum.elim (fun _ ↦ t j) (fun i ↦ c.time t (.inr i) (1 : Fin 2) - c.auxCap.val) j.1

/-- Upper time boundary: next jump; at the right end, self on a leg,
or the other auxiliary jump plus the spread cap. -/
def upper (t : c.Color) (j : c.Jump) : ℝ :=
  if h : j.2.val + 1 < c.num j.1 then c.time t j.1 ⟨j.2.val + 1, h⟩
  else Sum.elim (fun _ ↦ t j) (fun i ↦ c.time t (.inr i) (0 : Fin 2) + c.auxCap.val) j.1

/-- Amplitude of perturbation as fraction of the current length: half the smaller gap,
clipping this gap below at zero and above according to the hardware knob. -/
def slack (t : c.Color) (j : c.Jump) : ℝ :=
  max 0 (min (1 - Real.exp (-c.knob.val))
    (min (1 - Real.exp (c.lower t j - t j)) (Real.exp (c.upper t j - t j) - 1))) / 2

/-- Length multiplier (sign true positive). -/
def wiggleScale (t : c.Color) (j : c.Jump) (b : Bool) : ℝ :=
  if b then 1 + c.slack t j else 1 - c.slack t j

open Classical in
/-- Change one jump timing. -/
def wiggle (t : c.Color) (j : c.Jump) (b : Bool) : c.Color :=
  fun k ↦ if k = j then t j + Real.log (c.wiggleScale t j b) else t k

/-- Clock configuration of the variant, aside from extra scalar. -/
def variantColor (t : c.Color) : c.Variant → c.Color
  | some (.inl (j, b)) => c.wiggle t j b
  | _ => t

/-- Smaller neighboring gap, capped at the hardware knob. -/
def extraGap (t : c.Color) (j : c.Jump) : ℝ :=
  min c.knob.val (min (t j - c.lower t j) (c.upper t j - t j))

/-- Time for extra scalar: between onset and next jump, using capped smaller neighboring gap.
(For layouts with a second actual jump right after onset and padded left boundaries.) -/
def extraTime (t : c.Color) (i : c.Panel) (b : Bool) : ℝ :=
  let j := c.onset i
  t j + c.extraGap t j * if b then 1 / 2 else 1 / 4

/-- Extra scalar expansion: panel (determining summand) and time. -/
def variantScalar (t : c.Color) : c.Variant → Option (c.Panel × ℝ)
  | some (.inr (i, b)) => some (i, c.extraTime t i b)
  | _ => none

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
