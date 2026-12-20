module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Lantern.Node
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Studio

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo Hearth Tunnel
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable [z.Printer]

/-- Sparse emission along activated gates:
to arbitrary nonzero precision through g, a sparse band is tight,
both at the gate (sparse loss not much higher than dense loss there)
and against arbitrary perturbations (sparse optimum not much lower than dense).
-/
def Radiator : Prop :=
  ∀ ⦃p d w X Y⦄, z.Charged p d w X Y → ∀ ε : gS.R, 0 < ε →
  ∃ b, Sparse b ∧
    z.harp.band (topAudible b) (d.score z.E) Y ≤ z.harp.cost d Y + topS.res ε.val ∧
    (z.harp.cost d).optimum w X ≤
      (z.harp.band (topAudible b) (d.score z.E)).optimum w X + topS.res ε.val

end OAI.NumberTheory.RankCircuits.Archive
