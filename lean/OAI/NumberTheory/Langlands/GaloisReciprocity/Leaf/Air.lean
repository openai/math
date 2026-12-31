module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.TimeGroup.BoxTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-! Local measure data and two tail bounds for building a station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory ArithmeticIntersections FundamentalCurve TimeGroup LieQuotient Tiles Angular
open scoped ENNReal


variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

/-- Region charged at scale M. -/
def radius (h : q ≤ c.q) (M : ℝ) : Set c.sky.Z :=
  boxTail (projOfLE h) 1 (Real.exp (-M))

variable [B.Valid] [T.Valid] [HaveStabilizers]

def total (c : Backdrop T) : Measure c.sky.Z :=
  lambda (Wave.omega c.q.G)

structure Air (h : q ≤ c.q) (C : ℝ) where
  nn : 0 ≤ C
  v : B.R.Place
  weight : v.weight = 1
  rat : v.canSpec.Rat
  good : v.canSpec.Good
  arch : v.Eval → Measure c.sky.Z
  walk : v.Eval → Setoid c.sky.Z
  walks (e) : walk e ∈ (zones h 1).walks
  supported (e) : ∀ᵐ z ∂arch e, ∀ u, (walk e).r u (u * z)
  overlapLaw (A : T.Atlas) [A.Valid] [A.Unit] (e) :
    Contact.OverlapLaw (arch e) 1 (e.tapeOverlap v.canSpec (c.seat A).l)
  arch_bound (e) {M : ℝ} (hm : 1 ≤ M) :
    arch e (radius h M) ≤ ENNReal.ofReal (C * M)
  finite : Measure c.sky.Z
  finite_bound {M : ℝ} (hm : 1 ≤ M) : finite (radius h M) ≤ ENNReal.ofReal C
  sum (f : Profile c.sky.G) :
    f.fee (total c) = f.fee finite + ∫⁻ e, f.fee (arch e) ∂v.law

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
