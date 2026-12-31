module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI

/-!
# Cross and drop totals
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open scoped InnerProductSpace

variable {d e ι : Type}
public abbrev nc (x : d → GaussRat) := GaussRat.toComplex ∘ x

variable [Division] [Fintype d] [Fintype e] [Fintype ι]
variable {R : Arith} {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}
variable {D E : Set (Width d)}
variable (x : ι → d → GaussRat) (y : ι → e → GaussRat)

namespace Scalar
section
variable (s D A B)

@[expose] public def stripCross : ℝ :=
  2 * brank (A 0) * ∑ i, (⟪s.vec A (nc (x i)), s.vec B (nc (y i))⟫_ℂ).re

@[expose] public def stripDrop : ℝ :=
  ∑ i, ∑ j, (vgram D A (nc (x i)) (nc (x j)) * star (gram B (nc (y i)) (nc (y j))) +
    s.vomega D A (nc (x i)) (nc (x j)) * star (s.homega B (nc (y i)) (nc (y j)))).re

end

end Scalar
end OAI.NumberTheory.Langlands.ED

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED
section
open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable [Division] {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]
variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}

/-- Net loss after overlap credit. -/
@[expose] public def Parade.rain (F : Parade P r G d) (l : t.Label G) (s : Scalar R)
    (w : ℝ) (N : Diagram e R.B) (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (f g : Profile G) : ℝ :=
  l.slotCost (f+g) + (s.stripCross (F.slot w f) N x y + s.stripCross (F.slot w g) N x y) +
    s.stripDrop (F.T w) N (F.domain w) x y

end
end OAI.NumberTheory.Langlands.FundamentalCurve
