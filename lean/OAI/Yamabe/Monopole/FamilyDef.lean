module

public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.Manifolds.Riemannian.Families

namespace OAI

/-!
# Smooth families of monopole equations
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

variable {T : Type} [TopologicalSpace T] [Space T]

/-- A smooth family (indexed by `T`) of good coefficients on `P`
on a fixed spatial subset. -/
structure RegularFamilyOn (P : Bundle X SO4) (q : T → Equation X) (s : Set X) : Prop where
  solder : P.SolderFamilyOn ⊤ (fun t => (q t).solderForm) s
  alpha : P.ConnectionFamilyOn ⊤ (fun t => (q t).rotationConnection) s
  prescription : Prescription.SmoothEquivariantOn (P.pull Prod.snd) SpinGaugeGroup.pos SpinGaugeGroup.selfDual
    (fun z => (q z.1).prescription z.2) (Prod.snd ⁻¹' s)

abbrev RegularFamily (P : Bundle X SO4) (q : T → Equation X) := RegularFamilyOn P q univ

end Equation

end Yamabe.Monopole

end

end

end OAI
