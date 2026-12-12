module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PresentationComplexity

/-!
# Uniform complexity

Spelling out the complexity hypotheses for a calculation at a single
scale and globally (in contrast to checking them along the ultrafilter).
These predicates do *not* include field membership.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Every variable has at least one coordinate. -/
def Clay.Positive (c : Clay) : Prop := ∀ i, Nonempty (c.V i)

/-- Bounds with common constant and exponent for convenience.
Counts ALL sites in use, not the maximum used on a single variable. -/
structure Bound (step d L : ℝ) (k : ℕ) (c : Clay) : Prop where
  rad : c.std.portLayout.rad ≤ L * step
  sites : (c.sites.card : ℝ) ≤ L
  size : c.size ≤ L * d
  number : c.number ≤ L * (max 1 step⁻¹) ^ k

variable {ι : Type}

/-- Global uniformity over the sequence. -/
def Budget (m : ValuedScale ι) (d : Bulk ι) (c : ι → Clay) : Prop :=
  ∃ L k, ∀ i, Bound (m.step i) (d i) L k (c i)

def Funded (m : ValuedScale ι) (d : Bulk ι) (X : Frame ι) (p : ∀ i, Tablet (X i)) : Prop :=
  Budget m d (fun i => (p i).clay)

def Covers (d : Bulk ι) (X : Frame ι) : Prop :=
  ∃ L, ∀ i, X.dim i ≤ L * d i

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
