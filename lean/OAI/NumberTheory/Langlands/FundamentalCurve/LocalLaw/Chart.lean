module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
public import Mathlib.Algebra.Order.Group.End

/-!
# Score charts

Represent points in a window by random scalar readings, relative to an
origin. A translation of the window can act by adding a fixed reading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

variable {L X : Type*} [Lattice L] [Ranked L] [Window L] [TopologicalSpace X]

/-- Relation saying point `x` has score `f`. The axioms will imply this
identifies a sublattice of the window with a sublattice of observables. -/
structure Chart (o : L) (m : Mean X) where
  reads : L → (X → ℝ) → Prop
  full : m.Full
  base : reads o 0
  continuous ⦃x f⦄ : reads x f → Continuous f
  rk_eq ⦃x f⦄ : reads x f → rk x - rk o = m.expect f
  shift ⦃x f⦄ : reads x f → ∀ t, reads (roll t x) (fun u => f u + t)
  sup ⦃x y f g⦄ : reads x f → reads y g → reads (x ⊔ y) (f ⊔ g)
  inf ⦃x y f g⦄ : reads x f → reads y g → reads (x ⊓ y) (f ⊓ g)

namespace Chart

variable {o : L} {m : Mean X} (C : Chart o m)

/-- The automorphism acts by adding the reading `s`. -/
structure Moves (g : L ≃o L) (s : X → ℝ) : Prop where
  forward ⦃x f⦄ : C.reads x f → C.reads (g x) (f + s)
  backward ⦃x f⦄ : C.reads x f → C.reads (g⁻¹ x) (f - s)

end Chart
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
