module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Azimuth
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open CategoryTheory.Langlands

open scoped Ac InnerProductSpace
open AG ED ArithmeticIntersections
open Division Section Section.Geo

variable [Curve] [OriginData] [LineData] [Division] [Realize]

class ClearNight [Curve] : Prop where
  panes (d : Type) [Fintype d] : IsScheme (TE d)

variable [ClearNight]
attribute [local instance] ClearNight.panes
variable {R : Arith} {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e]


def trivialLine (d : Type) [Fintype d] : Sky d := QC.unit (TE d)
def markLine (x : d → GaussRat) : Sky d :=
  (QC.pull (TE.eval x)).obj theta.sheaf

/-- Clear height family formulation, QC vector bundles. -/
structure BundleFamily (s : Scalar R) (F : Assignment d R.B) : Prop
    extends Elliptic s.target F where
  pos : 0 < brank (F (trivialLine d))

/-- External product: elliptic family with the desired natural splitting on vector bundles. -/
structure BundleProduct (s : Scalar R) (F : Assignment d R.B) (G : Assignment e R.B)
    (H : Assignment (d ⊕ e) R.B) : Prop extends Elliptic s.target H where
  natural : Nonempty ((skyHorizon d e).Glow (tensorBi R.B) F G H)

/-- Mark height, rise in degree per rank. -/
def Q (F : Assignment d R.B) (x : d → GaussRat) : ℝ :=
  bdeg (F (markLine x)) / brank (F (markLine x)) -
    bdeg (F (trivialLine d)) / brank (F (trivialLine d))

variable [R.NeutralTensor] (U : R.wires.Sub) (s : Scalar R) (c : Bool)
abbrev Assign (d : Type) [Fintype d] := Assignment d (U.horiz c).R.B

def vecVB (F : Assign U c d) := U.hvec s c (lines F)

local notation "A" => Assign U c
local notation "t" => U.scalar s c
local notation "v" => vecVB U s c

/-- `fc:main:harmonic`, Gram realization + density at a stage, on actual
bundles. Use vecVB, i.e. v on the line diagram. -/
structure Signal : Prop where
  equivalence (d : Type) [Fintype d] : EllipticEquivalence d (t).target
  restrict {d : Type} [Fintype d] {F : A d} :
    BundleFamily t F → Family t (lines F)
  prolong {d : Type} [Fintype d] {X : Diag U c d} :
    Family t X → ∃ F : A d, BundleFamily t F ∧ X.IsoOn (lines F) Set.univ
  product {d e : Type} [Fintype d] [Fintype e] {F : A d} {G : A e} :
    BundleFamily t F → BundleFamily t G → ∃ H, BundleProduct t F G H
  restrict_product {d e : Type} [Fintype d] [Fintype e] {F : A d} {G : A e} {H} :
    BundleFamily t F → BundleFamily t G → BundleProduct t F G H →
    BundleFamily t H ∧ Product t (lines F) (lines G) (lines H)
  mark {d : Type} [Fintype d] {F : A d} :
    BundleFamily t F → ∀ x, brank (F (markLine x)) = brank (F (trivialLine d)) ∧
      Q F x = q (lines F) x
  pairing {d e : Type} [Fintype d] [Fintype e] {F : A d} {G : A e} {H} :
    BundleFamily t F → BundleFamily t G → BundleProduct t F G H →
    ∀ x y, (⟪v F (GaussRat.toComplex ∘ x), v G (GaussRat.toComplex ∘ y)⟫_ℂ).re =
      (Q H (Sum.elim x y) - Q F x - Q G y) / 2
  defect {d : Type} [Fintype d] {F : A d} {H} :
    BundleFamily t F → BundleProduct t F F H →
    ∀ x, Q F x - ‖v F (GaussRat.toComplex ∘ x)‖^2 = Q H (Sum.elim x (-x)) / 2
  dense : Dense {u : U.height s c | ∃ F : A Unit, BundleFamily t F ∧ u = v F 1}

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
