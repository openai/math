module

public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Square criterion

P7 prop:square, separating size and integrality arguments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [IsAlgClosed k]

/-- Upper bound on weights on coinvariants of the tensor square
(at g, arithmetic degree s, bound q^(s*w)). -/
def SquareBound (D : WD k W) (g : W) (w : ℝ) : Prop :=
  ∀ x ∈ (D.tensor D).coinv.roots g, AllNormLe x ((q W : ℝ) ^ (deg g * w))

/-- Test purity and integrality by tensor squares. -/
class SquareCriterion : Prop where
  /-- Purity from the two upper bounds (integrality not needed). -/
  pure_of_squareBound {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD k W) (w : ℝ) (b : ℤ) {g : W} (hg : 0 < deg g)
    (h : D.SquareBound g w)
    (h' : (D.dual.tate b).SquareBound g (2 * b - w)) :
    D.Pure w
  /-- Integrality conclusion, one-sided. Apply also to the twisted dual. -/
  isIntegral_of_square {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD k W) {g : W} (hg : 0 < deg g)
    (h : ∀ x ∈ (D.tensor D).coinv.roots g, IsIntegral ℤ x) :
    ∀ x ∈ D.r.roots g, IsIntegral ℤ x

export SquareCriterion (pure_of_squareBound isIntegral_of_square)

end OAI.NumberTheory.Langlands.WD
