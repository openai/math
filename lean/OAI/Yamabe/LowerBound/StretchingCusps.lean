module

public import OAI.Yamabe.LowerBound.StretchingConditions
public import OAI.Yamabe.LowerBound.IdealMetric
import OAI.Yamabe.LowerBound.CuspStretch.LocalDecomposition

/-!
Each ideal pants metric gives a family of stretched metrics with controlled area and scalar
curvature.
-/

namespace OAI

namespace Yamabe.LowerBound

open Manifolds Surgery Klein

/-- An ideal pants metric admits a family stretching its cusps. -/
public theorem IdealMetric.admitsStretch {m : Riemannian Pants}
    (h : IdealMetric m) : AdmitsStretch := by
  obtain ⟨r, hr, hc⟩ := h.cuff
  have hw : 0 < width := by unfold width; positivity
  obtain ⟨ρ, hρ, hlt⟩ := exists_between (lt_min hw hr)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  refine ⟨ρ, hρ, h₁, fun δ hp hδ => ?_⟩
  let s : CuspStretch.StretchData :=
    ⟨m, h, ρ, h₁, fun i z hpos hz => hc i z hpos (hz.trans h₂), δ, hp, hδ⟩
  exact s.exists_stretch

end Yamabe.LowerBound

end OAI
