module

public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Manifolds.Tube.Identification

namespace OAI

@[expose] public section

noncomputable section

open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The tube is orientation-preserving for the given manifold orientations. -/
def Tube.Oriented (t : Tube X Y) (o : Orientation X) (p : Orientation Y) : Prop :=
  (Orientation.real.prod p).PreservesOrientationOn o t.embedding t.domain

/-- Orientation of the seam induced from the ambient. The convention is
positive-time first (outward first for `Side.neg`, *inward* first for
`Side.pos`). -/
def Tube.orien (t : Tube X Y) (o : Orientation X) : Orientation Y :=
  fun y => (LinearOrientation.prod LinearOrientation.real).symm (o.pullWithin t.embedding t.domain (0, y))

variable {A B G H : Type*}
  [TopologicalSpace A] [Space A] [Model A G] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace B] [Space B] [Model B H] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- All the embeddings are orientation-preserving. -/
structure Glue.Oriented (g : Glue A B X Y) (oa : Orientation A) (ob : Orientation B)
    (o : Orientation X)
    (p : Orientation Y) : Prop where
  left : oa.PreservesOrientation o g.left
  right : ob.PreservesOrientation o g.right
  tube : g.tube.Oriented o p
  leftTube : g.leftTube.Oriented oa p
  rightTube : g.rightTube.Oriented ob p

/-- Sign for Stokes. Surface terms on one-sided tubes use outward-normal-first
orientation. A two-sided tube is internal and has no term. -/
def Side.boundarySign : Side → ℝ
  | .neg => 1
  | .pos => -1
  | .both => 0

end Yamabe.Manifolds

end

end

end OAI
