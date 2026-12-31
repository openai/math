module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Generic
public import OAI.NumberTheory.Langlands.Trial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.OfCategoryRank

/-! Point ranks for PP trials. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith

variable {R : Arith} {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}
  (F : AF C R.B) (t : PPTrial V J X)

/-- Cut inputs. -/
abbrev Inputs (F : AF C R.B) (V : C → Type) :=
  ∀ Y, V Y → Sb (R.gen (F Y))

variable (y : Inputs F V)

def Rational : Prop :=
  ∀ Y i, Bundle.Rational (F Y) (y Y i)

/-- PP rank on rational inputs: specialize at the point functor,
use marker masks deciding between top and bottom (true for top). -/
def pointPrice (P : PointFunctor R) (y : Inputs F V) (c : J → Bool) : ℝ :=
  let G := F.seq (R.obj.seq P.F.toAF)
  G.rankPP.len <| t.read (S := G.pp.toRawPP)
    (fun {Y} i => P.sp (F Y) (y Y i))
    (fun j => if c j then ⊤ else ⊥)

/-- Generic PP rank on any inputs. -/
def genericPrice (c : J → Bool) : ℝ :=
  (F.seq R.gen).rankPP.len <| t.read (S := (F.seq R.gen).pp.toRawPP)
    (fun {Y} i => y Y i)
    (fun j => if c j then ⊤ else ⊥)

/-- Laws for the PP point ranks on arbitrary inputs. -/
structure Prices (fee : Point R → Inputs F V → (J → Bool) → ℝ) : Prop where
  continuous (c) : Continuous fun p : Point R × Inputs F V => fee p.1 p.2 c
  rational (P : PointFunctor R) (y : Inputs F V) (hy : Rational F y) (c) :
    fee P.point y c = pointPrice F t P y c
  generic (y c) : fee (Point.generic R) y c = genericPrice F t y c
  dense : Dense {y : Inputs F V | Rational F y}

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
