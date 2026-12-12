module

public import Mathlib.Topology.UnitInterval

/-!
# Orbit trees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recurrence

open scoped unitInterval

inductive Tree (A : Type*)
| leaf
| node (a : A) (child : Tree A)
| chord (left right : Tree A) (t : I)

def Tree.run {A X : Type*} (node' : A → X → X) (chord' : X → X → I → X) (x : X) :
    Tree A → X
  | .leaf => x
  | .node a child => node' a (child.run node' chord' x)
  | .chord left right t => chord' (left.run node' chord' x) (right.run node' chord' x) t

end OAI.NumberTheory.Transcendence.Schanuel.Recurrence
