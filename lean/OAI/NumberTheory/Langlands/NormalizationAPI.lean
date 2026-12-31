module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.Dagger
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.FRep.Positive
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-!
# The analytic orders

P9 bk:euler; use only for geometric representations and with the
canonical WD construction satisfying the full theory.
We use `EulerData` with *only finite factors*, taking WD on the actual
representation (not semisimplification). The complex identification is
fixed, including in the induction statement (base field change).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

namespace FRep

variable [LocalWDData] {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)

/-- Geometric Euler data (finite factors only; dummy archimedean/conductor). -/
def eulerData : EulerData F where
  roots v := (X.wd v).eulerRoots.map ι
  arch _ := 0
  conductor := 1
  conductor_pos := zero_lt_one

/-- P9 Euler function, in conventions using geometric Frobenius. -/
def L (T : Finset (FinPlace F)) : MerUnits :=
  ((X.eulerData ι).omit T).L

/-- Order at 0 of the finite Euler product with T omitted. -/
def ordL (T : Finset (FinPlace F)) : ℤ :=
  (X.L ι T).ord 0


open Classical in
/-- Local pole multiplicity, geometric side. -/
def oneCount (v : FinPlace F) : ℕ :=
  (X.wd v).eulerRoots.count 1

/-- Statements of analytic normalization, for geometric X.
The SES field only claims additivity when all bad places
are removed. -/
structure Normalization [PeriodRings] : Prop where
  continuation (T) : ((X.eulerData ι).omit T).Continues (X.L ι T)
  increment (T) : X.ordL ι T = X.ordL ι ∅ + ∑ v ∈ T, (X.oneCount v : ℤ)
  iso {Y} (e : X.Iso Y) (T) : X.ordL ι T = Y.ordL ι T
  prod {Y : FRep (QpBar p) (AbsGal F)} (hY : Y.Geometric) (T) :
    (X.prod Y).ordL ι T = X.ordL ι T + Y.ordL ι T
  dim_zero (h : X.dim = 0) (T) : X.ordL ι T = 0
  ses {A B} (e : SES A X B) {T : Finset (FinPlace F)} (ht : ∀ v ∉ T, X.Good v) :
    X.ordL ι T = A.ordL ι T + B.ordL ι T
  tate (a : ℤ) (T) : (X.tate a).L ι T = (X.L ι T).translate a
  reflection (hx : X.Simple) :
    X.dagger.ordL ι ∅ - X.ordL ι ∅ = (X.posHT : ℤ) - X.dPlus
  right (hx : X.Simple) {w : ℤ} (hw : X.HasWeight ι w) (hn : 0 ≤ w) :
    X.dagger.ordL ι ∅ = -(X.h0 : ℤ)
  no_one (hw : X.HasWeight ι (-1)) (v) : X.oneCount v = 0
  central_nonneg (hw : X.HasWeight ι (-1)) : 0 ≤ X.ordL ι ∅
  central_dual (hw : X.HasWeight ι (-1)) : X.dagger.ordL ι ∅ = X.ordL ι ∅
  central_ind {K : Type} [Field K] [NumberField K]
    (hw : X.HasWeight ι (-1)) (f : ClosureHom K F) : (X.galInd f).ordL ι ∅ = X.ordL ι ∅

theorem Normalization.central [PeriodRings] {X : FRep (QpBar p) (AbsGal F)} {ι}
    (h : X.Normalization ι) (hw : X.HasWeight ι (-1)) (T) :
    X.ordL ι T = X.ordL ι ∅ := by
  simp [h.increment T, h.no_one hw]

end FRep

/-- Analytic input, via `hX.normalization ι`. -/
class BlochKato.AnalyticOrders [PeriodRings] [LocalWDData] : Prop where
  orders {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    X.Normalization ι

open BlochKato

theorem FRep.Geometric.normalization [PeriodRings] [LocalWDData] [AnalyticOrders]
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    X.Normalization ι := AnalyticOrders.orders hX ι

end OAI.NumberTheory.Langlands
