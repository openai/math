module

public import OAI.NumberTheory.Langlands.Wires.ThroughDefs

/-!
# Coefficient image length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
  (W : Wires N C) {X Y : N}

/-- Image length (coefficient rank) at a given width. -/
def crk (d : ℝ) (f : W.Mat X Y) : ℝ :=
  (len C).rk (W.coeff f d)

lemma crk_nonneg (d : ℝ) (f : W.Mat X Y) :
    0 ≤ W.crk d f := (len C).rk_nonneg _

end OAI.NumberTheory.Langlands.Wires
