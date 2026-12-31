module

public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Further definitions: unimodular groups, Haar quotients by discrete groups
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

/-- Trivial modular character. -/
class Unimodular (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : Prop where
  mod_eq_one : ∀ g : G, modularCharacter g = 1

attribute [simp] Unimodular.mod_eq_one

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G]

/-- Quotient Haar integration by `ν` for a discrete subgroup. -/
structure IsDQHaar (i : H →* G) (dg ν : Measure G) : Prop where
  lintegral : ∀ {f : G → ℝ≥0∞}, Measurable f →
    ∫⁻ g, f g ∂dg = ∫⁻ g, (∑' h, f (i h * g)) ∂ν

/-- Quotient Haar measure on G by a discrete H (counting measure).
No topology or measurable space needed on H. -/
noncomputable def dQHaar (i : H →* G) (dg : Measure G) : Measure G :=
  letI : MeasurableSpace H := ⊤
  qHaar i count dg

instance (i : H →* G) (dg : Measure G) : SigmaFinite (dQHaar i dg) := by
  unfold dQHaar
  let : MeasurableSpace H := ⊤
  exact inferInstanceAs (SigmaFinite (qHaar i count dg))

/-- Injective homomorphism with discrete range. -/
structure DiscreteEmbedding [TopologicalSpace G] (i : H →* G) : Prop where
  injective : Function.Injective i
  discreteTopology : DiscreteTopology i.range

end OAI.NumberTheory.Langlands
