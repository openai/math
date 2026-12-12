module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgTangent
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgLine
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSLifts

/-!
# Infinitesimal rigidity inputs for cor:H-CI

Scalar infinitesimal stabilizers, and an infinitesimal Torelli criterion:
a first-order variation δ that has vanishing infinitesimal period
variation (here, the specific Hodge liftability condition suffices)
comes from an infinitesimal projective transformation and ideal multiples.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

/-- Scalar infinitesimal stabilizers in nonexceptional positive-dimensional
formats (with at least one equation). -/
class LieRigidity : Prop where
  lieScalar {P : Format} (hm : 0 < P.m) (hr : 0 < P.r) (hP : ¬P.Exceptional)
    {f : Eqns P ℂ} (hf : f.Good) : f.LieScalar

/-- Infinitesimal Torelli criterion. -/
class LineDetector : Prop where
  tangent {P : Format} (hm : 0 < P.m) (hr : 0 < P.r) (hP : ¬P.Exceptional)
    {f δ : Eqns P ℂ} (hf : f.Good)
    {A : IVHS.Param} (hline : (f.line δ A).Good)
    (hlift : IVHS.LiftsForms P.m
      (IVHS.Param.incl ((f.line δ A).cart (A.ev 0 A.good_zero) (f.line_zero δ A)))) :
    f.Tangent δ

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
