module

public import OAI.Yamabe.Surgery.Pants.SurfaceDefinitions
public import OAI.Yamabe.Manifolds.Model

namespace OAI

/-!
# The smooth model on pants

This file only sets up data for the smooth structure. Base coordinates at
`a` in pants are via the inverse of a panel chart; pick a side containing
`a` when it lies on both sides. The panel extends to an open neighbourhood
of its entire side by reflection.

See `OAI.Yamabe.Surgery.Pants.Surface` for theorems, in particular that both panel charts
are local diffeomorphisms on their extended domains.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.Pants

open Set Manifolds

local notation "B" => ℝ × ℝ

/-- A side containing `a`. -/
def pick (a : Pants) : Bool := Classical.choose a.foldHeight_mem

/-- Inverse chart on the open set `panel b '' W`. -/
def unpanel (b : Bool) : Pants → B := Function.invFunOn (panel b) W

-- Default to the constant ambient specialization if the coordinate
-- function were discontinuous. This convention permits defining the
-- smooth structure's data independently of proofs.
open Classical in
instance : Space Pants where
  ambient := B
  embedding a := if ContinuousAt (unpanel (pick a)) a then unpanel (pick a) else fun _ => 0
  continuousAt_embedding a := by
    split
    · assumption
    · exact continuousAt_const
  parameters := Unit
  parameter _ := ()
  continuous_parameter := continuous_const

instance : Unparameterized Pants := ⟨fun _ _ => rfl⟩

open Classical in
instance : Model Pants (ℝ × ℝ) where
  coord a := unpanel (pick a)
  fromCoords a _ := panel (pick a)
  mark a y := if y ∈ panel (pick a) '' W then y else a

end Yamabe.Surgery.Pants

end

end

end OAI
