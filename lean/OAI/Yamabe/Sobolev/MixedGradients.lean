module

public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Manifolds.BundleTangent
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Bundle.MixedSections
import OAI.Yamabe.Sobolev.ConeRegularity

namespace OAI

/-! # Raising the order via gradients

At high Sobolev orders, if a field and all its derivatives (in the tangent frame)
vary in MixedRegularity families, the field belongs to a MixedRegularity family of order one higher.
Requires a halfspace chart. Proof uses an inward-cone gradient parametrix: apply
FTC along inward rays, average with a smooth kernel in ray vectors, and show
one derivative gain as a Fourier multiplier.
-/

namespace Yamabe.Sobolev

open Manifolds

sobModels X D

variable {P E : Type} [TopologicalSpace P] [Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : X} {f : P → X → E} {m : ℕ} [HighOrder m] {n : ℕ∞}
  {s : Set P} {p : P}

variable [HasBoundaryCharts X ⊤]

public theorem MixedRegularityWithin.succ
    (h : MixedRegularityWithin n m f s p x)
    (hd : ((tangentBundle X).hom (1 : VectorBundle X E)).MixedSectionWithin n m (fun q => diff (f q)) s p x) :
    MixedRegularityWithin n (m+1) f s p x := (Cone.gain h hd)

public theorem MixedRegularity.succ
    (h : MixedRegularity n m f p x)
    (hd : ((tangentBundle X).hom (1 : VectorBundle X E)).MixedSection n m (fun q => diff (f q)) p x) :
    MixedRegularity n (m+1) f p x := MixedRegularityWithin.succ h hd

end Yamabe.Sobolev

end OAI
