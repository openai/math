module

public import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Quotient Haar integration

Basic definitions for integrating on a quotient by a closed subgroup. We use **left**
Haar measures and quotient by the **left** action of `H` on `G`. Unlike an invariant
measure on the coset space, this construction needs no unimodularity.

Technically convenient feature: `qHaar i dh dg` is an actual measure **on `G`** rather than
on the quotient. Its defining property (`IsQHaar`) is the fiber-integration formula; thus it
can be used to evaluate quotient integrals, while the integrands need not be packaged as
functions on a quotient space. Many measures satisfy `IsQHaar` (e.g., concentrated on an
Iwasawa transversal); their integrals agree on functions satisfying `QEquivariant`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped NNReal ENNReal

variable {G H : Type*} [Group G] [Group H]

/-- Transform under `H` according to its modular character.

For unimodular `H`, this just says that `f` is invariant under left translation by `H`.
-/
def QEquivariant [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {E : Type*} [SMul ℝ≥0 E] (i : H →* G) (f : G → E) : Prop :=
  ∀ h g, f (i h * g) = Measure.modularCharacter h • f g

variable [MeasurableSpace G] [MeasurableSpace H]

/-- Quotient Haar integration by `ν`: the fiber-integration formula with left measures. -/
structure IsQHaar (i : H →* G) (dh : Measure H) (dg ν : Measure G) : Prop where
  lintegral : ∀ {f : G → ℝ≥0∞}, Measurable f →
    ∫⁻ g, f g ∂dg = ∫⁻ g, ∫⁻ h, f (i h * g) ∂dh ∂ν

def QHaarSpec (i : H →* G) (dh : Measure H) (dg ν : Measure G) : Prop :=
  IsQHaar i dh dg ν ∧ SigmaFinite ν ∧ ν ≪ dg ∧ dg ≪ ν

/-- A sigma-finite quotient Haar measure, chosen in the measure class of `dg`.

Use with `i` a closed embedding of second-countable locally compact Hausdorff groups and
`dh`, `dg` left Haar measures. See `isQHaar_qHaar`.
-/
def qHaar (i : H →* G) (dh : Measure H) (dg : Measure G) : Measure G :=
  open Classical in if h : ∃ ν, QHaarSpec i dh dg ν then h.choose else 0

instance (i : H →* G) (dh : Measure H) (dg : Measure G) :
    SigmaFinite (qHaar i dh dg) := by
  unfold qHaar
  split
  · rename_i h; exact h.choose_spec.2.1
  · infer_instance

end OAI.NumberTheory.Langlands
