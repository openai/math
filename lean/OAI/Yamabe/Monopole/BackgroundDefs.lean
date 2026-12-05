module

public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Monopole.SpinAxes

namespace OAI

/-!
# Validity of a monopole equation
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

/-- The background defines good coefficients on `P` within a set.
Validity of `P` itself is assumed separately when needed. -/
structure RegularBackgroundOn (P : Bundle X SO4) (q : Equation X) (s : Set X) : Prop where
  solder : P.SmoothSolderOn ⊤ q.solderForm s
  alpha : P.SmoothConnectionOn ⊤ q.rotationConnection s
  prescription : Prescription.SmoothEquivariantOn P SpinGaugeGroup.pos SpinGaugeGroup.selfDual q.prescription s

abbrev RegularBackground (P : Bundle X SO4) (q : Equation X) := RegularBackgroundOn P q univ

end Equation

end Yamabe.Monopole

end

end

end OAI
