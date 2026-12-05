module
public import OAI.Yamabe.Manifolds.Space.Smoothness
public import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace OAI

/-!
# Leafwise manifold structure

`Model X E` chooses charts in the normed space `E`. The parameter is constant
along each leaf. The chart centered at a point identifies its tangent fiber
with `E`, so sections have a fixed fiber type.

`RegularModel X n` requires smooth charts and inverses up to order `n`,
unique differentials and dense interior on each leaf. The chart images
may have boundary or corners.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Yamabe.Manifolds

/-- Chart model of a (possibly leafwise) manifold. -/
class Model (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)]
    (E : outParam (Type*)) where
  /-- Forward chart map on `chartSource x`. -/
  coord : X → X → E
  /-- Inverse chart map on `chartImage x`. -/
  fromCoords : X → Param (Space.parameters X) → E → X
  /-- Marking the domain: `mark x y = y` iff y in chart source. This
  convention lets model products of vector spaces be definitionally
  equal to the products as vector spaces. When a particular source
  `s ∋ x` is desired, one can take `mark x y := if y ∈ s then y else x`. -/
  mark : X → X → X

export Model (coord fromCoords)

/-- The model type. Equivalent to writing `E`, but more explicit about
instances (in particular to ensure inclusion of `[Model X E]` argument). -/
abbrev TangentFiber (X : Type*) [TopologicalSpace X] [Space X] {E : Type*} [Model X E] : Type _ :=
  E

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]

/-- Chart source. -/
def chartSource (x : X) : Set X := {y | Model.mark x y = y}

/-- Leaf of x. -/
def leafSet (x : X) : Set X := {y | Space.parameter y = Space.parameter x}

/-- Chart inverse on the leaf of x. -/
def inverseCoord (x : X) : E → X := fromCoords x (Space.parameter x)

/-- Image of s in leafwise chart. -/
def leafTargetOn (x : X) (s : Set X) : Set E := coord x '' ((chartSource x ∩ leafSet x) ∩ s)

/-- Leafwise chart target (set in E). -/
def leafTarget (x : X) : Set E := coord x '' (chartSource x ∩ leafSet x)

/-- Chart map recording both position and vertical coordinates. -/
def fullChart (x : X) (y : X) : Param (Space.parameters X) × E := (Space.parameter y, coord x y)

/-- Boundaryless chart target. -/
def chartImage (x : X) : Set (Param (Space.parameters X) × E) := fullChart x '' chartSource x

/-- Uncurried chart inverse. -/
def chartInverse (x : X) (p : Param (Space.parameters X) × E) : X := fromCoords x p.1 p.2

/-- Manifold regularity. -/
class RegularModel (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] {E : outParam (Type*)}
    [outParam (Model X E)] [outParam (NormedAddCommGroup E)] [outParam (NormedSpace ℝ E)]
    (n : ℕ∞) : Prop where
  mem (x : X) : x ∈ chartSource x
  isOpen (x : X) : IsOpen (chartSource x)
  leftInv (x : X) : LeftInvOn (chartInverse x) (fullChart x) (chartSource x)
  smoothOn_coord (x : X) : SmoothOn n (coord x) (chartSource x)
  smoothOn_chartInverse (x : X) : SmoothOn n (chartInverse x) (chartImage x)
  uniqueDiff (x y : X) : UniqueDiffOn ℝ (coord x '' (chartSource x ∩ leafSet y))
  denseInterior (x y : X) :
    coord x '' (chartSource x ∩ leafSet y) ⊆ closure (interior (coord x '' (chartSource x ∩ leafSet y)))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sufficient leafwise thickness of s for derivative-within at x. -/
def UniqueDiffWithinLeaf (s : Set X) (x : X) : Prop :=
  UniqueDiffWithinAt ℝ (leafTargetOn x s) (coord x x)

/-- Sufficient leafwise thickness of s for derivative-within on s. -/
def UniqueDiffOnLeaves (s : Set X) : Prop := ∀ x ∈ s, UniqueDiffWithinLeaf s x

variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Leafwise differential within. -/
def diffWithin (f : X → Y) (s : Set X) (x : X) : E →L[ℝ] F :=
  fderivWithin ℝ (coord (f x) ∘ f ∘ inverseCoord x) (leafTargetOn x s) (coord x x)

/-- Leafwise differential. -/
abbrev diff (f : X → Y) : X → E →L[ℝ] F := diffWithin f univ

/-- Interior (leafwise sense). -/
def Inside (x : X) : Prop := leafTarget x ∈ 𝓝 (coord x x)

/-- Boundaryless. Does not include regularity. -/
class Boundaryless (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] {E : outParam (Type*)}
    [outParam (Model X E)] [outParam (NormedAddCommGroup E)] : Prop where
  inside (x : X) : Inside x

section Instances

instance (priority := 20) Model.self (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Model E E where
  coord _ := fun z => z
  fromCoords _ _ := fun z => z
  mark _ := fun z => z

instance Model.prod : Model (X × Y) (E × F) where
  coord x y := (coord x.1 y.1, coord x.2 y.2)
  fromCoords x p z := (fromCoords x.1 p.1 z.1, fromCoords x.2 p.2 z.2)
  mark x y := (mark x.1 y.1, mark x.2 y.2)

instance Model.pi {ι : Type*} [Fintype ι] (X E : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, Space (X i)] [∀ i, Model (X i) (E i)] :
    Model (∀ i, X i) (∀ i, E i) where
  coord x y i := coord (x i) (y i)
  fromCoords x p z i := fromCoords (x i) (p i) (z i)
  mark x y i := mark (x i) (y i)

instance Model.paramProd (P : Type*) [TopologicalSpace P] :
    Model (Param P × X) E where
  coord x y := coord x.2 y.2
  fromCoords x p z := (p.1, fromCoords x.2 p.2 z)
  mark x y := (y.1, mark x.2 y.2)

open Classical in
instance (priority := 5) Model.subtype (q : X → Prop) : Model (Subtype q) E where
  coord x y := coord x.val y.val
  fromCoords x p z := if h : q (fromCoords x.val p z) then ⟨_, h⟩ else x
  mark x y := if mark x.val y.val = y.val then y else x

end Instances

end Yamabe.Manifolds

end

end

end OAI
