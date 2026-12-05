module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import OAI.Yamabe.Manifolds.BundleTangent
public import OAI.Yamabe.Manifolds.Alternating.Frame

namespace OAI

/-!
# Exterior derivative

`exteriorDerivativeWithin α s` is the exterior derivative within `s` of an ordinary (trivial coefficients)
differential form on a Space with Model. `dr α` takes `s = univ`.

Smoothness of a raw differential form `α : Form X V p` valued in a vector bundle `Q`
is expressed by the VectorBundle predicates `(Q.forms p).SmoothSectionWithin` etc. For trivial coefficients,
one may put `Q := 1`.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds

variable {X Y E F U V : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bundle of alternating tensors. -/
def Bundle.alternatingTensors (P : VectorBundle X U) (Q : VectorBundle X V) (p : ℕ) :
    VectorBundle X (Alternating U V p) :=
  ⟨fun x y => Alternating.frame (P.frame x y) (Q.frame x y)⟩

variable [TopologicalSpace X] [Space X] [Model X E]
variable [TopologicalSpace Y] [Space Y] [Model Y F]

/-- Unbundled differential form. -/
abbrev Form (X : Type*) [TopologicalSpace X] [Space X] [Model X E]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (p : ℕ) :=
  X → Alternating E V p

/-- Bundle of differential forms valued in `Q`. -/
abbrev Bundle.forms (Q : VectorBundle X V) (p : ℕ) : VectorBundle X (Alternating E V p) :=
  (tangentBundle X).alternatingTensors Q p

variable {p : ℕ}

/-- Pullback of a form, using the derivative within set. -/
def pullFormWithin (f : X → Y) (s : Set X) (α : Form Y V p) : Form X V p :=
  fun x => Alternating.pull (diffWithin f s x) (α (f x))

abbrev pullForm (f : X → Y) := pullFormWithin (V := V) (p := p) f Set.univ

/-- Exterior derivative within a set: alternation of first jets calculated in the
standard coordinate frame at the given point. -/
def exteriorDerivativeWithin (α : Form X V p) (s : Set X) : Form X V (p + 1) :=
  fun x => .alternatizeUncurryFin
    (diffWithin (fun y => Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (α y)) s x)

abbrev exteriorDerivative (α : Form X V p) := exteriorDerivativeWithin α Set.univ

end Yamabe.Manifolds

end

end

end OAI
