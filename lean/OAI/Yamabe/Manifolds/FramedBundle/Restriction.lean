module
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.FramedBundle.Collar

namespace OAI

/-! Tubular potentials and connection restriction for framed bundles. -/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {X EX Y EY : Type}
  [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace Y] [Space Y] [Model Y EY]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY]

/-- Potential in the tubular frame. -/
abbrev FramedBundle.potential (P : FramedBundle X Y G) (t : Tube X Y) (A : Connection X G) :
    Connection (ℝ × Y) G :=
  (P.bundle.pull t.embedding).potentialWithin P.frame (Connection.pullWithin t.embedding t.domain A) t.domain

variable {L EL R ER : Type}
  [TopologicalSpace L] [Space L] [Model L EL]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [TopologicalSpace R] [Space R] [Model R ER]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER]

/-- Restriction to the left piece. -/
abbrev BundleGluing.leftConn (P : BundleGluing L R X Y G) (g : Glue L R X Y)
    (A : Connection X G) : Connection L G :=
  (P.whole.bundle.pull g.left).gauge P.left.bundle P.identifyLeft (Connection.pull g.left A)

/-- Restriction to the right piece. -/
abbrev BundleGluing.rightConn (P : BundleGluing L R X Y G) (g : Glue L R X Y)
    (A : Connection X G) : Connection R G :=
  (P.whole.bundle.pull g.right).gauge P.right.bundle P.identifyRight (Connection.pull g.right A)

end Yamabe.Manifolds

end

end

end OAI
