module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram

/-!
# Rays: elementary subobjects from jet readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr

variable {V A G : Type} {C : Ac} [Abel C]
variable (D : Diagram C V A G) (W : World V A G)
variable (x : A → ℝ) (a : V → ℝ)

/-- Elementary observation of depth `t`. -/
def ray (w : ℝ) (J : Band G) (v : V) (t : ℝ) : Sb (D.box x a) :=
  (D.test v x a (W.hub v x) w J (a v) (a v + t)).range

/-- Observing a given mask at places with the indicated depths. -/
def row [Fintype V] (w : ℝ) (J : Band G) (t : V → ℝ) : Sb (D.box x a) :=
  Finset.univ.sup fun v => ray D W x a w J v (t v)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
