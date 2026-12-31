module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse

/-!
# Unary trails and moves between horizontal bundles
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section
open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Rationality, strict at wandering points, depth lower bound on compact orbits. -/
structure Trail (X Y : L.H.Bundle) (p : L.CompactPt → ℝ)
    (f : Mor X.gen Y.gen) : Prop where
  rat : X.Rat Y f
  wandering (x : L.Pt) : ¬ IsCompact (MulAction.orbit L.Z x) → X.StrictAt Y x.toPoint f
  compact (x : L.CompactPt) : ↑(p x) ≤ x.depth X Y f

/-- Both ways, and transverse budget on lattice distance. -/
structure Trek (X Y : L.H.Bundle) (p q : L.CompactPt → ℝ) (b : ℝ)
    (g : IsoA X.gen Y.gen) : Prop where
  hom : L.Trail X Y p g.hom
  inv : L.Trail Y X q g.inv
  cost : L.transverse (X.domain Y g.hom).quot + L.transverse (Y.domain X g.inv).quot ≤
    b * X.rank

/-- A trek with symmetric error, on bundles of positive rank. -/
def Move (X Y : L.H.Bundle) (p e : L.CompactPt → ℝ) (b : ℝ) : Prop :=
  0 < X.rank ∧ ∃ g, L.Trek X Y (p-e) (-p-e) b g

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
