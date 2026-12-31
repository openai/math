module

public import OAI.NumberTheory.Langlands.FRep.Arithmetic
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.CommonDefs
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import OAI.NumberTheory.Langlands.FRep.Res

/-!
# Uniform models for mixed extensions
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

/-- cor:pair-mixed. No semisimplicity assumed. -/
def MixedModels [PeriodRings] [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (ι : AlgClosure ℚ →+* QpBar p), X.Geometric →
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧
      ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
        {V : FRep (QpBar p) (AbsGal K)} (v : FinPlace K),
        (X.galRes f).withTate.TensorGenerated V →
        DefinedWD ι D (V.wd v).fss
