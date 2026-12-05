module

public import OAI.Yamabe.Degree.GaugeDegree

namespace OAI

/-! ## Equivariant perturbations spanning the cokernel -/

set_option autoImplicit false

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

namespace Transversality

public structure Perturbation (a : AffineAction G X) (b : SmoothRepresentation G Y)
    (ν : X → P →L[ℝ] Y) : Prop where
  sm : ContDiff ℝ ∞ ν
  equiv (p : P) : Equivariant a b (fun x => ν x p)
  compact (p : P) (x : X) : IsCompactOperator (fderiv ℝ (fun y => ν y p) x)

@[expose] public def Spans (f : X → Y) (ν : X → P →L[ℝ] Y) (x : X) : Prop :=
  Surjective ((ν x).coprod (fderiv ℝ f x))

end Transversality
end Yamabe.Degree

end

end OAI
