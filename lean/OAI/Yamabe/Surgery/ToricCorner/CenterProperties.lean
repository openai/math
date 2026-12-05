module

public import OAI.Yamabe.Surgery.ToricCorner.Bounds
public import OAI.Yamabe.Surgery.ToricCorner.ShearTail

namespace OAI

public section
open scoped ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

/-- Center data for a developed corner.

`L` is the common scale; actual widths include a bend-dependent factor.
The construction does not use `exc`, but matching requires globally compatible
frames (i.e., `Match`, not just `Fits`). -/
structure CenterConditions (F : Sector → ℝ → Vec → MetricCoefficients) (B C : ℝ) : Prop where
  smooth (s L) : 0 < L → ContDiff ℝ ∞ (F s L)
  symm (s L) (hL : 0 < L) (p : Vec) : (F s L p).matrix.IsSymm
  swap (s L) : 0 < L → F s L = pullCoord switch (F s.swap L)
  cross {s t : Sector} {L : ℝ} {p : Vec} :
    s.Valid → t.Valid → s.Match t → 0 < L → p 0 = 0 → 0 ≤ p 1 →
      F s L =ᶠ[𝓝 p] pullCoord s.x.seam.bend.cross (F t L)
  tail {s : Sector} {L : ℝ} {p : Vec} :
    s.Valid → 0 < L → 0 ≤ p 0 → B * L ≤ p 1 →
      F s L =ᶠ[𝓝 p] tail s.x.seam (L * s.x.seam.bend.scale) 1 1
  bounds {s : Sector} {L : ℝ} {p : Vec} :
    s.Valid → 0 < L → 0 ≤ p 0 → 0 ≤ p 1 →
      Bounds (F s L) p C (max (p 0) L) (max (p 1) L)
  tiny (s L) (hL : 0 < L) (p : Vec) : SmallDefects (F s L) p 0

end Yamabe.Surgery.ToricCorner

end

end OAI
