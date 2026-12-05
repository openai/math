module

public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.Boundary.CollarPack
public import OAI.Yamabe.TorusCap.FourierBase

namespace OAI

/-!
# Cylinder formula (statement)
-/

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Compactness
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false

open Yamabe.Manifolds Yamabe.Monopole Collar

/-- First-order part of the ordinary monopole operator on the Hexagonal cylinder. -/
@[expose] def firstW (u : Cyl → BoundaryFiber) (s : Set Cyl) (x : Cyl) : TangentialFiber :=
  (diffWithin u s x (1,0)).tan +
  ∑ i : Fin 3, (BoundaryFiber.sym i (diffWithin u s x (0, Hexagonal.e i))).tan

/-- Identities for the ordinary monopole operator and its linearization. -/
structure Formula (Q : BoundaryFiber →L[ℝ] BoundaryFiber →L[ℝ] TangentialFiber) : Prop where
  packOut_opW {s : Set Cyl} (hs : UniqueDiffOnLeaves s) {z : Configuration Cyl} (hz : SmoothOn 1 z s)
      {x : Cyl} (hx : x ∈ s) :
    packOut (cylinderEquation.operatorWithin 1 z s x) =
      firstW (pack ∘ z) s x + Q (pack (z x)) (pack (z x))
  packOut_linW {s : Set Cyl} (hs : UniqueDiffOnLeaves s) {z dz : Configuration Cyl}
      (hz : SmoothOn 1 z s) (hdz : SmoothOn 1 dz s) {x : Cyl} (hx : x ∈ s) :
    packOut (cylinderEquation.linearizationWithin 1 z dz s x) =
      firstW (pack ∘ dz) s x +
        (Q (pack (z x)) (pack (dz x)) + Q (pack (dz x)) (pack (z x)))

end Yamabe.TorusCap.Boundary.Compactness

end

end

end OAI
