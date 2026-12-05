module

public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Solder.FrameConnection

namespace OAI

/-!
# Ordinary monopole equation
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Equation

/-- Background coefficients for the ordinary monopole equations.
Uses the Levi-Civita spin connection, computed within a set. -/
def ordinaryW (P : Bundle X SO4) (θ : Solder X E4) (s : Set X) : Equation X where
  solderForm := θ
  rotationConnection := θ.leviCivitaWithin P s
  prescription := fun _ => Spinor.moment

abbrev ordinary (P : Bundle X SO4) (θ : Solder X E4) := ordinaryW P θ univ

end Equation

end Yamabe.Monopole

end

end

end OAI
