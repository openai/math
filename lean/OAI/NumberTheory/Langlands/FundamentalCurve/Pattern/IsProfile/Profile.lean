module

public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry

/-!
# Smooth cylindrical cutoffs

Definition `fc:gates:pattern` (profiles). We distinguish envelopes in
general (only continuous) and profile envelopes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Smooth cylindrical cutoff. -/
structure IsProfile (a : Pattern (TimeGroup K)) : Prop where
  cutoff : a.IsCutoff
  smooth : CylSmooth a.height

theorem IsProfile.cylTest {a : Pattern (TimeGroup K)} (h : a.IsProfile) :
    CylTest a.height :=
  ⟨h.smooth, by rw [HasCompactSupport, h.cutoff.tsupport_eq]; exact a.isCompact⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
