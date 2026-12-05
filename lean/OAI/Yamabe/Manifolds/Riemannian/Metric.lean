module

public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.Gram.Forms
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable (X)

/-- A candidate metric. -/
abbrev Riemannian := X → Gram (TangentFiber X)

/-- A solder field maps tangent vectors into a fixed vector space. -/
abbrev Solder (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  X → TangentFiber X →L[ℝ] V

end

/-- Pullback of metrics. -/
def Riemannian.pullWithin (f : X → Y) (s : Set X) (g : Riemannian Y) : Riemannian X :=
  fun x => (g (f x)).pull (diffWithin f s x)

abbrev Riemannian.pull (f : X → Y) (g : Riemannian Y) : Riemannian X :=
  Riemannian.pullWithin f univ g

/-- Orthogonal product metric. -/
def Riemannian.cross (g : Riemannian X) (h : Riemannian Y) : Riemannian (X × Y) :=
  fun x => (g x.1).cross (h x.2)

namespace Solder

variable {V : Type*} [NormedAddCommGroup V]

section Pull

variable [NormedSpace ℝ V]

/-- Pullback of solder fields. -/
def pullWithin (f : X → Y) (s : Set X) (θ : Solder Y V) : Solder X V :=
  fun x => θ (f x) ∘L diffWithin f s x

abbrev pull (f : X → Y) (θ : Solder Y V) : Solder X V :=
  pullWithin f univ θ

end Pull

variable [InnerProductSpace ℝ V]

/-- The metric induced by a solder field. -/
def metric (θ : Solder X V) : Riemannian X :=
  fun x => (Gram.std V).pull (θ x)

/-- Adjust a solder field for another metric by positive square root. -/
def vary (θ : Solder X V) (g : Riemannian X) : Solder X V :=
  fun x => θ x ∘L (g x).transport (θ.metric x)

end Solder

end Yamabe.Manifolds

end

end

end OAI
