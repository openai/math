module

public import OAI.Yamabe.Monopole.AlmostKahlerDef
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation

namespace OAI

/-!
# Validity of calibrated geometry

A germ has valid geometry if realized by a smooth adapted coframe θ and
real one-form α with dα = ω. Smooth families require jointly smooth
presentations, locally on parameter × space (d taken only in space).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Complex (I)
open scoped Yamabe.NormedInstances
open Filter Topology

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F]
    [NormedSpace ℝ F]
variable {P : Type} [TopologicalSpace P] [Space P]

/-- Pullback by a map of spaces. -/
def mpull (f : X → Y) (a : Y → TwistedAlmostKahler F) : X → TwistedAlmostKahler E :=
  fun x => pull (diff f x) (a (f x))

/-- Bare torsion in a presentation. -/
def bare (θ : Solder X E4) (α : Form X ℝ 1) : Form X ℂ 3 :=
  fun x => exteriorDerivative (fun y => beta (θ y)) x + I • Alternating.scalarWedge (α x) (beta (θ x))

/-- Logarithmic differential. -/
def logDiff (q : X → ℝ) : Form X ℝ 1 :=
  fun x => (q x)⁻¹ • Alternating.of1 (diff q x)

/-- Weighted torsion in a presentation. -/
def weighted (θ : Solder X E4) (α : Form X ℝ 1) (q : X → ℝ) : Form X ℂ 3 :=
  fun x => bare θ α x + Alternating.scalarWedge (logDiff q x) (beta (θ x))

/-- Data from a presentation. -/
def ofPresentation (θ : Solder X E4) (α : Form X ℝ 1) (q : X → ℝ) (x : X) : TwistedAlmostKahler E :=
  ofFrame (θ x) (q x) (bare θ α x) (weighted θ α q x)

/-- Pointwise conditions on a presentation. -/
structure Matches (o : Orientation X) (g : Riemannian X) (a : X → TwistedAlmostKahler E)
    (θ : Solder X E4) (α : Form X ℝ 1) (x : X) : Prop where
  pos : 0 < (a x).q
  inv : (θ x).IsInvertible
  orient : o x = θ.orient x
  metric : g x = θ.metric x
  dr_alpha : exteriorDerivative α x = omega (θ x)
  data : a x = ofPresentation θ α (fun y => (a y).q) x

/-- Germ presentation of calibrated geometry. -/
structure Presents (o : Orientation X) (g : Riemannian X) (a : X → TwistedAlmostKahler E)
    (θ : Solder X E4) (α : Form X ℝ 1) (x : X) : Prop where
  theta : ((tangentBundle X).hom (1 : VectorBundle X E4)).SmoothSectionAt ⊤ θ x
  alpha : ((1 : VectorBundle X ℝ).forms 1).SmoothSectionAt ⊤ α x
  q : SmoothAt ⊤ (fun y => (a y).q) x
  local_match : ∀ᶠ y in 𝓝 x, Matches o g a θ α y

/-- Validity of calibrated geometry. -/
def Valid (o : Orientation X) (g : Riemannian X) (a : X → TwistedAlmostKahler E) (x : X) : Prop :=
  ∃ θ α, Presents o g a θ α x

/-- Germ presentation for a family. -/
structure FramePresentation (o : Orientation X) (g : P → Riemannian X)
    (a : P → X → TwistedAlmostKahler E)
    (θ : P → Solder X E4) (α : P → Form X ℝ 1) (p : P) (x : X) : Prop where
  theta : (((tangentBundle X).hom (1 : VectorBundle X E4)).pull Prod.snd).SmoothSectionAt ⊤ (Function.uncurry θ) (p, x)
  alpha : (((1 : VectorBundle X ℝ).forms 1).pull Prod.snd).SmoothSectionAt ⊤ (Function.uncurry α) (p, x)
  q : SmoothAt ⊤ (fun y : P × X => (a y.1 y.2).q) (p, x)
  local_match : ∀ᶠ y in 𝓝 (p, x), Matches o (g y.1) (a y.1) (θ y.1) (α y.1) y.2

/-- Validity of calibrated geometry in a family. -/
def FrameValidity (o : Orientation X) (g : P → Riemannian X) (a : P → X → TwistedAlmostKahler E)
    (p : P) (x : X) : Prop :=
  ∃ θ α, FramePresentation o g a θ α p x

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
