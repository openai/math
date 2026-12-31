module

public import OAI.Analysis.Langlands.Exponent
public import OAI.NumberTheory.Langlands.Slope
public import OAI.NumberTheory.Langlands.FRep.Subrep
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.Jordan.Defs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.Mean
public import OAI.NumberTheory.Langlands.Extensions.Multiset.Paired
public import OAI.NumberTheory.Langlands.WD.Filtration

/-!
# Hodge bounds and equality (Theorem C): statement
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Extensions
open WeilDegree

namespace WD
variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

/-- Jordan block sizes of monodromy. -/
def monoSizes : Multiset ℕ :=
  (Multiset.range D.r.dim).bind fun m =>
    Multiset.replicate (Jordan.count D.N 0 m) (m+1)

/-- Grades for a block of size `d`. -/
def blockGrades (d : ℕ) : Multiset ℤ :=
  Multiset.tabulate d fun i => 1 - (d : ℤ) + 2 * i

/-- Monodromy grades. -/
def grades : Multiset ℤ :=
  D.monoSizes.bind blockGrades

end WD

variable [PeriodRings] [LocalWDData] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- WD image of a local subrepresentation. -/
def FRep.localWDRange {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (X : FRep (QpBar p) (AbsGal K)) (S : X.Subrep) : Submodule (QpBar p) X.localWD :=
  LinearMap.range ((X.sub S).localWDMap (X.subtype S)).r.toLinearMap

variable {F : Type} [Field F] [NumberField F] (X : FRep (QpBar p) (AbsGal F))
  (v : FinPlace F) (g : LocalWeil v.Comp)
  (i : QpBar p →+* ℂ) (P : QpBar p →+* QpBar ℓ)

namespace FRep

open ArithmeticGeometry.Langlands

/-- Global mean Hodge polygon. -/
def meanHT : Multiset ℝ :=
  Multiset.orderMean X.dim Finset.univ fun τ => (X.ht τ).map Int.cast

/-- Fiberwise mean Hodge polygon. -/
def fiberHT : Multiset ℝ :=
  Multiset.orderMean X.dim (v.labelFiber P) fun τ => (X.ht τ).map Int.cast

/-- Complex exponent polygon (`g` of degree one). -/
def wdExponents : Multiset ℝ :=
  ((X.wd v).r.roots g).map (complexExp v.q i)

/-- Slope polygon (`g` of degree one). -/
def wdSlopes : Multiset ℝ :=
  ((X.wd v).r.roots g).map (padSlope v.q P)

/-- Sum of generalized eigenspaces over the last `n − k` complex exponents;
intended at a strict break after `k` entries (including `0` or `n`). -/
def wdUpper (k : ℕ) : Submodule (QpBar p) (X.wd v) :=
  ⨆ x, ⨆ (_ : complexExp v.q i x ∈ (X.wdExponents v g i).lastN (X.dim - k)),
    Module.End.maxGenEigenspace ((X.wd v).r.ρ g) x

/-- Contact indices which are strict breaks (including endpoints). -/
def contacts : Set ℕ :=
  {k | k ≤ X.dim ∧ (X.wdExponents v g i).HasBreak k ∧
    (X.wdExponents v g i).lowSum k = X.meanHT.lowSum k}

/-- The simple factors have a common weight. -/
def FactorsArith (w : ℚ) : Prop :=
  ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → Y.arithWeight = w

/-- Nested family of local subrepresentations at all contacts with strict break. -/
structure ContactFlag where
  step : X.contacts v g i → (X.loc v).Subrep
  anti : Antitone step
  /-- Characterized by the WD image, i.e. existence *and uniqueness*. -/
  range (k : X.contacts v g i) (S : (X.loc v).Subrep) :
    (X.loc v).localWDRange S = X.wdUpper v g i k ↔ S = step k
  dim (k : X.contacts v g i) : ((X.loc v).sub (step k)).dim = X.dim - k
  labels (k : X.contacts v g i) (τ : PEmbedding p v.Comp) :
    ((X.loc v).sub (step k)).localHT τ = ((X.loc v).localHT τ).lastN (X.dim - k)

end FRep

namespace WeightMonodromy

/-- Newton polygon, monodromy, and contact transfer (at any valuation). -/
structure HodgeSlopes : Prop where
  slopes : (X.wdSlopes v g P).MajorizedBy (X.fiberHT v P)
  paired : ((X.wd v).r.roots g).Paired
    (complexExp v.q i) (padSlope v.q P) X.meanHT (X.fiberHT v P)
  mono : ((X.wd v).grades.map Int.cast).MajorizedBy (X.wdSlopes v g P).spread
  spread : (X.wdSlopes v g P).spread.MajorizedBy (X.fiberHT v P).spread
  indep (g' : LocalWeil v.Comp) (hg' : deg g' = 1) :
    X.wdSlopes v g P = X.wdSlopes v g' P

/-- Conclusions of Theorem C. -/
structure HodgeBounds : Prop where
  roots : ∀ x ∈ (X.wd v).r.roots g, IsAlgebraic ℚ x
  /-- So the grades are the monodromy filtration jumps. -/
  grades (j : ℤ) :
    ((X.wd v).grades.filter (· ≤ j)).card =
      Module.finrank (QpBar p) ((X.wd v).fil j)
  complex : (X.wdExponents v g i).MajorizedBy X.meanHT
  indep (g' : LocalWeil v.Comp) (hg' : deg g' = 1) (i' : QpBar p →+* ℂ) :
    X.wdExponents v g i = X.wdExponents v g' i' ∧
    ∀ k, X.wdUpper v g i k = X.wdUpper v g' i' k
  slopes {l : ℕ} [Fact l.Prime] (hl : v.p.val = l) (P : QpBar p →+* QpBar l) :
    HodgeSlopes X v g i P
  contact : Nonempty (X.ContactFlag v g i)
  pure {w : ℚ} (hp : X.FactorsArith w) (k : X.contacts v g i) :
    ∃ j : ℤ, X.wdUpper v g i k = (X.wd v).fil j ∧
      (k.1 < X.dim → (j : ℝ) = w - 2 * (X.wdExponents v g i).orderStat k)
  /-- At full equality, every monodromy step is realized. -/
  covers {w : ℚ} (hp : X.FactorsArith w) (he : X.wdExponents v g i = X.meanHT) (j : ℤ) :
    ∃ k : X.contacts v g i, X.wdUpper v g i k = (X.wd v).fil j

/-- Theorem C (`thm:hodge` of Paper 7): majorization bounds and the canonical
local Galois subrepresentations at equality. -/
class HodgeAPI : Prop where
  bounds {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (v : FinPlace F) (g : LocalWeil v.Comp) (hg : deg g = 1) (i : QpBar p →+* ℂ) :
      HodgeBounds X v g i

end WeightMonodromy
end OAI.NumberTheory.Langlands
