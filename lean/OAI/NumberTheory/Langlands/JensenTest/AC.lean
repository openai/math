module

public import OAI.NumberTheory.Langlands.JensenTest.Test
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.LocallyConstant.Basic

/-!
Scalar criterion for Jensen recovery of analytic composites tested by the thermal seam.

On an algebra of bounded continuous scalar functions (our "analytic" functions),
assume a Jensen comparison with center via a tight finitely additive mean.
Require local constancy of harmonic shifts, which in our applications are just
affine in the amplitude piecewise constant on center / terminal / outer parts.
-/

public section

namespace OAI.NumberTheory.Langlands.JensenTest

variable {Ω K : Type*} [TopologicalSpace Ω] [NormedField K]

/-- Analytic criterion. -/
structure AC (J : JensenTest Ω) (R : Subalgebra K (Ω → K)) : Prop where
  tight : J.source.Tight
  lc {h : Ω → ℝ} : h ∈ J.h → IsLocallyConstant h
  bounded {f : Ω → K} : f ∈ R → HasBound f
  continuous {f : Ω → K} : f ∈ R → Continuous f
  log_mean {f : Ω → K} : f ∈ R → ∀ {d : Ω → ℝ}, HasBound d →
    (∀ x, ‖f x‖ ≤ Real.exp (d x)) → ‖f J.center‖ ≤ Real.exp (J.source d)

end OAI.NumberTheory.Langlands.JensenTest
