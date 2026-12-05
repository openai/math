module

public import OAI.Yamabe.Degree.GaugeDegree

namespace OAI

/-!
# Optional absolute degree

A small convenience bundling index/orientability checks into degree transport.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

open Classical in
/-- `some n` means integral (index zero and orientable), absolute degree `n`.
Use when `FredholmEquation` (any index) and `IsolatedLocus`. -/
def absDegree? (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) (K : Set X) :
    Option ℕ :=
  if FredholmEquation a b f 0 ∧ Orientable a b f then some (absoluteDegree a b f K) else none

/-- Zeros in a region. -/
def zeros {X Y : Type} [Zero Y] (f : X → Y) (s : Set X) : Set X :=
  s ∩ f ⁻¹' {0}

end Yamabe.Degree

end

end

end OAI
