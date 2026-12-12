module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.RegisterCrossing
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet

/-!
# Cyclic crossing

*Arithmetic estimates* F4, *p-adic Schanuel* cyclic crossing. In fact LatinSquare squares work.
A LatinSquare square is encoded by a row of permutations
with each column also a permutation.
So in cyclic (or more generally commutative group)
notation with P = Y − X, we can take the permutation
applying the following to the second coordinate:

* High path, X controlling: P ↦ X + P
* Low path, Y controlling: P ↦ Y − P

Then we read out the product states in the labels (X,Y)
and (Y,X), respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- LatinSquare square test for a row of permutations. -/
def LatinSquare {α : Type} (f : α → Equiv.Perm α) : Prop :=
  ∀ p, Function.Bijective (fun x => f x p)

lemma latin_add (α : Type) [AddCommGroup α] : LatinSquare (@Equiv.addLeft α _) :=
  fun p => (Equiv.addRight p).bijective

lemma latin_sub (α : Type) [AddCommGroup α] : LatinSquare (@Equiv.subLeft α _) :=
  fun p => (Equiv.subRight p).bijective

section
variable {ι : Type} {m : ValuedScale ι} {X : Safe m}

def change (f : ∀ i, X i → Equiv.Perm (X i)) : X ◇ X ⇝ X ◇ X :=
  AdmissibleGate.perm (fun i => byKey (f i))
end

/-- The two geodesics and products rule.
At each hull point `i`, the coordinate change gate
is controlled by the first input (the first coordinate
unchanged) and the second output is computed by a LatinSquare square. -/
structure Paths {ι : Type} {m : ValuedScale ι} {W : Safe m → Type 1} [Wires W]
    [∀ X, MetricSpace (W X)] (tile : (X : Safe m) → ℝ → ℝ → W X) : Prop where
  highPath {X : Safe m} (hx : X.Warm)
    (f : ∀ i, X i → Equiv.Perm (X i)) (hf : ∀ i, LatinSquare (f i))
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Stroke (high (tile X) (change f) a b c) (X.rate / 2)
  lowPath {X : Safe m} (hx : X.Warm)
    (f : ∀ i, X i → Equiv.Perm (X i)) (hf : ∀ i, LatinSquare (f i))
    {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) :
    Stroke (low (tile X) (change f) a c d) (X.rate / 2)
  plus (α : Type) [AddCommGroup α] : LatinSquare (@Equiv.addLeft α _)
  minus (α : Type) [AddCommGroup α] : LatinSquare (@Equiv.subLeft α _)
  simultaneous (α : Type) [AddCommGroup α] (x y z : α) :
    (y+z)-(x+z) = y-x
  products {X Y : Safe m}
    {p : ℝ → W X → Prop} {r : ℝ → W Y → Prop} {s t : ℝ}
    (hp : Stroke p s) (hr : Stroke r t) :
    Stroke (duet p r) (s + t)

end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
