module

public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Gauge.ActionOperations
import OAI.Yamabe.TorusCap.Divisor.AddedEquation

namespace OAI

/-!
# Appending a finite dimensional equation
-/

set_option autoImplicit false

public section
noncomputable section

open Filter Set
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Degree

namespace Yamabe.Degree

variable
  {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]
  {c : SmoothRepresentation G V} {s : X → V}

theorem FredholmEquation.add_row (hf : FredholmEquation a b f i)
    (he : Equivariant a c s) (hs : ContDiff ℝ ∞ s) :
    FredholmEquation a (b.prod c) (fun x => (f x, s x)) (i - Module.finrank ℝ V) :=
  TorusCap.Divisor.add_row hf he hs

theorem FredholmEquation.del_row (h : FredholmEquation a (b.prod c) (fun x => (f x, s x)) i) :
    FredholmEquation a b f (i + Module.finrank ℝ V) :=
  TorusCap.Divisor.del_row h

end Yamabe.Degree

end

end

end OAI
