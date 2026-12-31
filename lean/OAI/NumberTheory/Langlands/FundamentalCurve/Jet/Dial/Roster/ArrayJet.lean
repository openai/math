module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic

/-!
# Array jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Roster

variable (r : Roster P L G ι) (B : Box L)

abbrev test (C : R.Bundle) (w : ℝ) (i : ι) : R.Bundle :=
  (r.coeff i).tensor (C.tensor (r.slot B w i))

def insert (C : R.Bundle) (w) (i : ι) :
    Mor (r.test B C w i).obj (C.tensor (r.S B w)).obj :=
  (twist _ _ _).hom ≫ₐ C.obj ◁ₐ r.incl B w i

def arrange (C : R.Bundle) (w) (X : ∀ i, (C.tensor (r.slot B w i)).Cut) :
    (C.tensor (r.S B w)).Cut :=
  Finset.univ.sup fun i =>
    ((r.test B C w i).map _ (r.insert B C w i)).push ((tLeft (r.coeff i).gen).sub (X i))

/-- Array jet: diagonal sum of individual jets with spectators. -/
def arrayJet (w) (C : R.Bundle) (Y : C.Cut) : (C.tensor (r.S B w)).Cut :=
  r.arrange B C w fun i => slotJet (r.label i) r.motion.sample B (w + r.offset i) C Y

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
