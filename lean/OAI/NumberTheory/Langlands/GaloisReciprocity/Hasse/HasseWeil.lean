module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Actual.GlobalFinal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Archive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.AdicChange
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Uniqueness
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.GrComparison
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.BarComparison
import OAI.AlgebraicGeometry.Langlands.Betti.AssemblyClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.AdicEvaluation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Final
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Standard.StandardClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.RankinSelberg
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Panels
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine

/-!
# The Hasse–Weil theorems of P8
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands FundamentalCurve GlobalLanglandsGroup HeckeLFunctions
open scoped Period.Canonical LocalWD.Canonical
open EtaleTheory

public theorem decomposition : BettiDecomp := by
  exact bettiDecomp Betti.report

attribute [local instance] etaleCohomology deRhamHodgeTrace
  Actual.finiteDimensionality decomposition

attribute [local instance] Spine.properBC concrete

local instance : GrComparison :=
  by
    have := Spine.concert
    let := deRhamHodge
    exact grComparison (compared Betti.report)

attribute [local instance]
  Actual.globalGeometric Actual.globalPure Actual.globalTrace
  Actual.globalHodge Actual.componentTrace Actual.geometricBC
  EnoughSpectra.proved spine backbone reciprocitySpine

public theorem uniqueness : Uniqueness := by
  let := glossaryInput
  have := coreAll.1
  have := coreAll.2.1
  obtain ⟨B,_⟩ := HaveBase.valid
  obtain ⟨T,_⟩ := HaveTower.valid B
  constructor
  intro F _ _
  exact recover (Closure.rankin_product F) (Closure.ze T (.of (algebraMap ℚ F)))

variable {F E : Type} [Field F] [NumberField F] [Field E]

/-- P8 hasse-parameters and hasse-weil. -/
public theorem hasseTheorem [NumberField E]
    (L : System F E) (σ : E →+* ℂ) (m : ℕ)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) :
    L.Archive σ m ι := by
  have := coreAll.1
  have := coreAll.2.1
  obtain ⟨B,_⟩ := HaveBase.valid
  obtain ⟨T,_⟩ := HaveTower.valid B
  let := glossaryInput
  let := uniqueness
  let := barComparison Betti.adicComparison
  exact (Final.hasseTheorem T).archive L σ m ι

/-- Dictionary supplement: V via local system on X. -/
public theorem baseFormula
    {G : Type} [Group G] [Fintype G] {ℓ : ℕ} [Fact ℓ.Prime]
    {X : Var F} {Y : Spc} {π : Quiver.Hom Y X.obj.left}
    (T : Presentation (G := G) X π) (U : FRep E G) (j : E →+* QpBar ℓ) (m : ℕ) :
    T.BaseFormula U j m := by
  exact T.baseFormula U j m

/-- Dictionary supplement: isobar completion description. -/
public theorem isobar_euler (A : Isobar F) :
    A.standardData = A.params.euler := by
  exact Standard.standard A

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
