module

public import OAI.Yamabe.Surgery.CalibrationData
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OAI

/-!
# Regularity of a family of recipes

Regular if locally given by a smoothly varying coframe and real connection
potential, with area given by curvature and (weighted) torsion by exterior
covariant d of canonical 2-form plus weight correction. All differential
conditions are only spatial.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]

/-- Joint smoothness of a family of spatial forms. -/
@[jet_goal a 2] def SmoothFormFamilyAt {n : ℕ} (a : P → Form X F n) (p : P) (x : X) : Prop :=
  (((1 : VectorBundle X F).forms n).pull (Prod.snd : P × X → X)).SmoothSectionAt ⊤ (fun z => a z.1 z.2) (p, x)

namespace SignedCalibration

/-- Model expression for weighted torsion. -/
def weightedTorsion (e f : Form X ℂ 1) (a : Form X ℝ 1) (l : Alternating E ℝ 1) (x : X) :
    Alternating E ℂ 3 :=
  let β : Form X ℂ 2 := fun y => e y ⋏ᵢ f y
  exteriorDerivative β x + l ⋏ᵣ β x + Complex.I • (a x ⋏ᵣ β x)

/-- Pointwise differential constraints. -/
structure FrameIdentities (w : X → SignedCalibration E)
    (e f : Form X ℂ 1) (a : Form X ℝ 1) (x : X) : Prop where
  weight_pos : 0 < (w x).weight
  logDerivative : (w x).logDerivative = Alternating.of1 (diff (fun y => Real.log (w y).weight) x)
  curvature : exteriorDerivative a x = (w x).area
  frame : w x = ofFrame (e x) (f x) (w x).weight (w x).logDerivative (weightedTorsion e f a (w x).logDerivative x)

/-- Local smooth presentation. -/
structure LocalFrame (w : P → X → SignedCalibration E)
    (e f : P → Form X ℂ 1) (a : P → Form X ℝ 1) (p : P) (x : X) : Prop where
  smoothWeight : SmoothAt ⊤ (fun z : P × X => (w z.1 z.2).weight) (p, x)
  smoothFirst : SmoothFormFamilyAt e p x
  smoothSecond : SmoothFormFamilyAt f p x
  smoothConnection : SmoothFormFamilyAt a p x
  laws : ∀ᶠ z in 𝓝 (p, x), FrameIdentities (w z.1) (e z.1) (f z.1) (a z.1) z.2

def RegularAt (w : P → X → SignedCalibration E) (p : P) (x : X) : Prop :=
  ∃ e f a, LocalFrame w e f a p x

def pullField (g : X → Y) (w : Y → SignedCalibration F) (x : X) : SignedCalibration E :=
  pull (diff g x) (w (g x))

def pullFamily (g : X → Y) (w : P → Y → SignedCalibration F) (p : P) : X → SignedCalibration E :=
  pullField g (w p)

end SignedCalibration

namespace CalibrationClass

/-- Local smooth realizability after choosing a sign. -/
def RegularAt (w : P → X → CalibrationClass E) (p : P) (x : X) : Prop :=
  ∃ v, SignedCalibration.RegularAt v p x ∧ ∀ᶠ z in 𝓝 (p, x), (v z.1 z.2).forgetSign = w z.1 z.2

def pullField (g : X → Y) (w : Y → CalibrationClass F) (x : X) : CalibrationClass E :=
  pull (diff g x) (w (g x))

def pullFamily (g : X → Y) (w : P → Y → CalibrationClass F) (p : P) : X → CalibrationClass E :=
  pullField g (w p)

end CalibrationClass
end Yamabe.Surgery

end

end OAI
