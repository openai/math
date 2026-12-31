module

public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Input for vertical renewal

Paper 2, `fc:alignment:data`. We use a passage rather than just an unrestricted
ultralimit. The vertical intervals are represented as horizontal bundles,
without choosing presentations. We allow the completed as well, and allow
any twisting place (see `twist` for normalization).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Filter
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Input data for vertical renewal. -/
structure Raise (I : Type) (m : PrimeMotion P G) (close : Bool)
    (d : Type) [Fintype d] where
  X : I → RelDiagram d (m.horiz close).R
  v : Place R
  c : I → ℝ
  r : Width d → ℝ

namespace Raise

variable {I : Type} {U : UFrame I} {S : Arith}
variable {m : PrimeMotion P G} {close : Bool} {d : Type} [Fintype d]
variable (D : Raise I m close d)

/-- Realize and twist. -/
abbrev twist (i : I) :=
  (D.X i).post (m.twist close D.v (D.c i))

/-- Translate, realize and twist. -/
abbrev moved (z : I → TimeGroup G) (i : I) :=
  (D.X i).post (m.moved close D.v (D.c i) (z i))

variable (p : Passage U (fun _ => R) S) (s : Scalar S)

/-- Vertical hypothesis: land a focused family after twisting. -/
structure Valid : Prop where
  zero : D.r 0 = 0
  lands : ∃ A, Lands p D.twist A ∧ s.Horizontal A ∧
    ∀ W, Bundle.Firm (R := S) (A W) (D.r W)

/-- Horizontal reference vector `w` with real pairing function `a`.

Requires a reference family giving `w`, landing on all widths.
This is different from hypothesis (i) in the paper which needs representatives
on just two widths but also imposes conditions at all indices.
Also bundles in the translated vertical hypotheses we need for this pairing. -/
structure Reference (x : d → GaussRat) (w : s.H) (a : TimeGroup G → ℝ) : Prop where
  lands : ∃ (e : Type) (_ : Fintype e) (Y : I → RelDiagram e R)
      (B : Diagram e S.B) (y : e → GaussRat),
    Lands p Y B ∧ s.Horizontal B ∧ s.vec B (GaussRat.toComplex ∘ y) = w
  continuous : Continuous a
  pair {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t)) :
    ∃ A, Lands p (D.moved z) A ∧ s.Horizontal A ∧
      (∀ W, Bundle.Firm (R := S) (A W) (t.scale * D.r W)) ∧
      ⟪s.vec A (GaussRat.toComplex ∘ x), w⟫_ℝ = a t

end Raise
end OAI.NumberTheory.Langlands.FundamentalCurve
