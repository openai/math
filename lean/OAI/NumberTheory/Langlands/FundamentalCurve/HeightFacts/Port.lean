module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Act
import OAI.NumberTheory.Langlands.ED.Family

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open CategoryTheory.Langlands

open scoped Ac InnerProductSpace
open AG ED ArithmeticIntersections
open Division Section Section.Geo

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable [ClearNight]
attribute [local instance] ClearNight.panes
variable {R : Arith} {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e]

open Arith


theorem sky_prolong
    (l : EllipticEquivalence d s.target) (r : EllipticEquivalence e s.target)
    {F G H} (f : Elliptic s.target F) (g : Elliptic s.target G)
    (h : Elliptic s.target H) (k : BundleSplit (tensorBi R.B) F G H) :
    ∃ p : (skyHorizon d e).Glow (tensorBi R.B) F G H,
      ∀ x y, ((skyNoon d e).restrict p).hom x y = k.hom x y :=
  (skyNoon d e).prolong l r s.preservesTensor f g h k

omit [OriginData] [LineData] [Division] [Realize]

theorem BundleFamily.right {F : Assignment d R.B} (f : BundleFamily s F)
    {Z : R.B} (hz : 0 < brank Z) : BundleFamily s (F.post (tRight Z)) where
  toElliptic := elliptic_post f.toElliptic (tRight Z) (s.preservesTensor.right Z)
  pos := by
    change 0 < brank ((F _ : R.B) ⊗ₒ Z)
    rw [brank_tensor]
    exact mul_pos f.pos hz

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
