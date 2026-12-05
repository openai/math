module
public import OAI.Yamabe.Manifolds.Lie.Charts
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import Mathlib.Analysis.Normed.Operator.Prod

namespace OAI

/-!
# Connections in pointwise trivializations

`P : Bundle X G` is a bundle whose frame at x is `P.frame x` (defined in a
neighborhood of x). A connection `A : Connection X G` stores at each x the value
of the connection one-form **in this frame** at x. Thus it has the same
type as a Lie-valued one-form, but a different regularity condition because
of the affine transformation law involving derivatives of transition
functions.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section
variable (X G V)

/-- Connection one-form, stored pointwise in a family of frames. -/
abbrev Connection := X → TangentFiber X →L[ℝ] Lie G

/-- Vector-bundle connection (defeq a GL-connection for Banach V). -/
abbrev VectorConnection := X → TangentFiber X →L[ℝ] V →L[ℝ] V

end

/-- Pullback of connections; also of one-forms. -/
def Connection.pullWithin (f : X → Y) (s : Set X) (A : Y → F →L[ℝ] V) (x : X) :
    E →L[ℝ] V :=
  A (f x) ∘L diffWithin f s x

abbrev Connection.pull (f : X → Y) (A : Y → F →L[ℝ] V) := Connection.pullWithin f Set.univ A

/-- Product of connections. -/
def Connection.prod (A : X → E →L[ℝ] V) (B : X → E →L[ℝ] W) :
    X → E →L[ℝ] V × W :=
  fun x => (A x).prod (B x)

/-- Change of structure group. -/
def Connection.push (ρ : G →G H) (A : Connection X G) : Connection X H :=
  fun x => ρ.dLie ∘L A x

/-- The adjoint vector bundle. -/
def Bundle.ad (P : Bundle X G) : VectorBundle X (Lie G) :=
  P.push (Lie.Ad G)

/-- The adjoint connection. -/
def Connection.ad (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (A : Connection X G) : VectorConnection X (Lie G) :=
  Connection.push (Lie.Ad G) A

namespace Bundle

/-- Forward gauge action. If u maps P to Q, transports A on P to a
connection on Q. -/
def gaugeWithin (P Q : Bundle X G) (u : X → G) (A : Connection X G) (s : Set X) : Connection X G :=
  fun x => (Lie.Ad G (u x)).toContinuousLinearMap ∘L A x +
    Lie.logDerivativeWithin ((P.frame x)⁻¹ * u⁻¹ * Q.frame x) s x

abbrev gauge (P Q : Bundle X G) (u : X → G) (A : Connection X G) :=
  P.gaugeWithin Q u A Set.univ

/-- Potential (the connection one-form) in the gauge g. -/
def potentialWithin (P : Bundle X G) (g : X → G) (A : Connection X G) (s : Set X) : Connection X G :=
  P.gaugeWithin 1 g⁻¹ A s

abbrev potential (P : Bundle X G) (g : X → G) (A : Connection X G) :=
  P.potentialWithin g A Set.univ

/-- Regularity of the connection in local potentials, within at a point.
Use under the standing local hypotheses: x ∈ s, UD s and P good of
regularity at least n+1. -/
def SmoothConnectionWithin (P : Bundle X G) (n : ℕ∞) (A : Connection X G) (s : Set X) (x : X) :
    Prop :=
  ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin (P.frame x) A s) s x

def SmoothConnectionAt (P : Bundle X G) (n : ℕ∞) (A : Connection X G) (x : X) : Prop :=
  P.SmoothConnectionWithin n A Set.univ x

def SmoothConnectionOn (P : Bundle X G) (n : ℕ∞) (A : Connection X G) (s : Set X) : Prop :=
  ∀ x ∈ s, P.SmoothConnectionWithin n A s x

def SmoothConnection (P : Bundle X G) (n : ℕ∞) (A : Connection X G) : Prop :=
  ∀ x, P.SmoothConnectionAt n A x

attribute [jet_goal A] SmoothConnectionWithin
attribute [jet_abbrev] SmoothConnectionAt SmoothConnectionOn SmoothConnection

/-- A default global smooth connection (if available). -/
def defaultConn (P : Bundle X G) : Connection X G :=
  Classical.epsilon (P.SmoothConnection ⊤)

/-- Covariant derivative on sections of a vector bundle. -/
def covariantDerivativeWithin (P : VectorBundle X V) (A : VectorConnection X V) (v : X → V)
    (s : Set X) (x : X) :
    E →L[ℝ] V :=
  diffWithin (fun y => (P.frame x y).symm (v y)) s x + (A x).flip (v x)

abbrev covariantDerivative (P : VectorBundle X V) (A : VectorConnection X V) (v : X → V) :=
  P.covariantDerivativeWithin A v Set.univ

/-- Curvature as an adjoint-bundle-valued 2-form. -/
def curvatureWithin (P : Bundle X G) (A : Connection X G) (s : Set X) : Form X (Lie G) 2 :=
  fun x =>
    let a : Form X (Lie G) 1 := fun y => Alternating.of1 (P.potentialWithin (P.frame x) A s y)
    exteriorDerivativeWithin a s x + (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (a x) (a x)

abbrev curvature (P : Bundle X G) (A : Connection X G) := P.curvatureWithin A Set.univ

end Bundle

/-- Induced connection on the Hom bundle. -/
def VectorConnection.hom (A : VectorConnection X V) (B : VectorConnection X W) :
    VectorConnection X (V →L[ℝ] W) :=
  fun x => ContinuousLinearMap.compL ℝ V W W ∘L B x -
    (ContinuousLinearMap.compL ℝ V V W).flip ∘L A x

/-- Induced connection on the direct sum. -/
def VectorConnection.sum (A : VectorConnection X V) (B : VectorConnection X W) :
    VectorConnection X (V × W) :=
  fun x => ContinuousLinearMap.prodMapL ℝ V V W W ∘L (A x).prod (B x)

/-- Transport along a vector bundle isomorphism φ : P → Q. -/
def Bundle.transportWithin (P : VectorBundle X V) (Q : VectorBundle X W) (φ : X → V ≃L[ℝ] W)
    (A : VectorConnection X V) (s : Set X) : VectorConnection X W :=
  fun x => -(((ContinuousLinearMap.compL ℝ W V W).flip
      (φ x).symm.toContinuousLinearMap) ∘L
    (P.hom Q).covariantDerivativeWithin (A.hom 0) (fun y => (φ y).toContinuousLinearMap) s x)

abbrev Bundle.transport (P : VectorBundle X V) (Q : VectorBundle X W) (φ : X → V ≃L[ℝ] W)
    (A : VectorConnection X V) :=
  P.transportWithin Q φ A Set.univ

end Yamabe.Manifolds

end

end

end OAI
