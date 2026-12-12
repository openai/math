module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskPoly

/-!
# Auxiliary register policy

By default take auxiliary registers of polynomial dimension or
dimension a power of 2 (or of our digit) with bounded log-rate.
Growth conditions along the cloud ultrafilter (as OperatorBounds etc.).
Dimensions here powers of 2 (etc.) at every index.

More generally, allow flexible masks including polynomial dimensions,
neat registers and binary neat registers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace Mask

variable {ι : Type}

section
variable [Digit] (m : ValuedScale ι)

def neat : Mask (Safe m) :=
  ⟨Safe.Neat, Safe.neat_unit, Safe.Neat.pair⟩

/-- Allows a bound along the ultrafilter, expressed as having a rate. -/
def radix : Mask (Safe m) where
  ok A := (∀ i, Alphabet (A i)) ∧ ∃ c, A.HasRate c
  unit := ⟨Safe.neat_unit.alpha, 0, Safe.hasRate_unit⟩
  pair {A B} := by
    rintro ⟨a,c,h⟩ ⟨b,d,k⟩
    exact ⟨fun i => inferInstanceAs (Alphabet (A i × B i)), _, h.pair k⟩

lemma neat_le_radix : neat m ≤ radix m :=
  fun _ (h : Safe.Neat _) => ⟨h.alpha, _, h.hasRate⟩

end

abbrev baseTwo : Digit := ⟨2, Nat.prime_two⟩

abbrev dyadic := @radix ι baseTwo
abbrev neatTwo := @neat ι baseTwo

variable [Digit]

inductive Library {m : ValuedScale ι} : Safe m → Prop where
  | pol {A} (h : (Mask.poly m).ok A) : Library A
  | bin {A} (h : (dyadic m).ok A) : Library A
  | radix {A} (h : (Mask.radix m).ok A) : Library A
  | pair {A B} (h : Library A) (k : Library B) : Library (A ◇ B)

/-- Standard auxiliary register collection, including polynomial
and binary-power dimensions. -/
def library (m : ValuedScale ι) : Mask (Safe m) :=
  ⟨Library, .pol (poly m).unit, Library.pair⟩

end Mask

namespace ThermalInput
variable [Digit]

class Policy (F : ThermalInput) where
  Bin : Mask (Safe F.C.mood)
  poly : Mask.poly _ ≤ Bin
  neat : Mask.neat _ ≤ Bin
  two : Mask.neatTwo _ ≤ Bin

abbrev regular (F : ThermalInput) : Policy F where
  Bin := Mask.library _
  poly := fun _ => Mask.Library.pol
  neat := fun _ h => .radix (Mask.neat_le_radix _ h)
  two := fun _ h => .bin (@Mask.neat_le_radix _ Mask.baseTwo _ _ h)

abbrev broad (F : ThermalInput) : Policy F :=
  ⟨Mask.all _, Mask.le_all _, Mask.le_all _, Mask.le_all _⟩

abbrev Bin (F : ThermalInput) [Policy F] : Mask (Safe F.C.mood) :=
  Policy.Bin

variable (F : ThermalInput) [Policy F]

lemma poly : Mask.poly _ ≤ F.Bin := Policy.poly

lemma ok {A : Safe F.C.mood} (h : A.Neat) : F.Bin.ok A :=
  Policy.neat h

open scoped Alphabet in
lemma page_ok (n : ℕ) (X : Type) [Alphabet X] : F.Bin.ok (F.page n X) :=
  F.ok ((F.sites n).neat_row X)

end ThermalInput

end OAI.NumberTheory.Transcendence.PeriodBounds
