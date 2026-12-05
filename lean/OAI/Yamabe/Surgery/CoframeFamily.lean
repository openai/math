module

public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.CalibrationFamilies

namespace OAI

/-! # Regularity of Lines

A family of Lines is regular if locally presented by a smooth
complex one-form e, a real connection potential a and a positive
weight q. The area of e must be the curvature of a. All differential
conditions are only spatial; everything is jointly smooth.
The definitions parallel those for signed calibration.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.SurfaceCalibration

open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]

def weightedTorsion (e : Form X ℂ 1) (a : Form X ℝ 1) (l : Alternating E ℝ 1) (x : X) :
    Alternating E ℂ 2 :=
  exteriorDerivative e x + l ⋏ᵣ e x + Complex.I • (a x ⋏ᵣ e x)

structure FrameIdentities (w : X → SurfaceCalibration E)
    (e : Form X ℂ 1) (a : Form X ℝ 1) (x : X) : Prop where
  weight_pos : 0 < (w x).weight
  logDerivative : (w x).logDerivative = Alternating.of1 (diff (fun y => Real.log (w y).weight) x)
  curvature : exteriorDerivative a x = (w x).area
  frame : w x = ofFrame (e x) (w x).weight (w x).logDerivative (weightedTorsion e a (w x).logDerivative x)

structure LocalFrame (w : P → X → SurfaceCalibration E)
    (e : P → Form X ℂ 1) (a : P → Form X ℝ 1) (p : P) (x : X) : Prop where
  smoothWeight : SmoothAt ⊤ (fun z : P × X => (w z.1 z.2).weight) (p, x)
  smoothFirst : SmoothFormFamilyAt e p x
  smoothConnection : SmoothFormFamilyAt a p x
  laws : ∀ᶠ z in 𝓝 (p, x), FrameIdentities (w z.1) (e z.1) (a z.1) z.2

def RegularAt (w : P → X → SurfaceCalibration E) (p : P) (x : X) : Prop :=
  ∃ e a, LocalFrame w e a p x

def pullField (g : X → Y) (w : Y → SurfaceCalibration F) (x : X) : SurfaceCalibration E :=
  pull (diff g x) (w (g x))

def pullFamily (g : X → Y) (w : P → Y → SurfaceCalibration F) (p : P) : X → SurfaceCalibration E :=
  pullField g (w p)

end Yamabe.Surgery.SurfaceCalibration

end

end

end OAI
