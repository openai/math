module
public import OAI.NumberTheory.ShaAV.PV.Basic

@[expose] public section

namespace SAV.PV

/-- Every section of O(d) for d ≥ 0 is given by a degree d form, phrased locally
in coordinate trivializations. This is the saturation property of projective
normality; no normality assumption on X. -/
def Full (X : PV) : Prop :=
  ∀ (d : ℕ) (f : X → ℂ),
    (∀ x i, X.var i x ≠ 0 → X.RegAt x (f / X.var i ^ d)) →
      f ∈ X.forms d

end SAV.PV
