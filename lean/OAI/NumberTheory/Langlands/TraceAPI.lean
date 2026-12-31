module

public import OAI.NumberTheory.Langlands.FRep.Recognized
public import OAI.NumberTheory.Langlands.FRep.Sparse
public import OAI.NumberTheory.Langlands.FRep.TensorMatch
public import OAI.NumberTheory.Langlands.FRep.Res

/-!
# Independence of the coefficient prime via first traces

Statements for P7 constituents, thm:trace.

We state the conclusions in a reusable pairwise form. Given a family with reference
as in thm:trace (even with sparse sampling):

* `RecognitionTheorem.sparse` gives `Recognized` for the reference.
* `compare` then `transfer` give `Recognized` for each member; in particular
  `SameTrace` holds pairwise.
* `LabelTheorem.compareLabels` matches tensor-generated classes pairwise and gives
  Jordan agreement at jointly good places. Apply also over any finite base extension:
  `TraceOK`, `SameTrace` and `Recognized` persist.
* `TraceTheorem.uniform` gives the uniform field, with the quantifier for the
  additional member *inside* that for the field.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')
variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Tensor matching with Jordan data agreement where both ambient members are good. -/
structure JordanMatch : Prop extends TensorMatch X ι Y ι' where
  jordan : ∀ {V W}, X.TensorGenerated V → Y.TensorGenerated W → V.SameTrace ι W ι' →
    ∀ v, X.BigGood v → Y.BigGood v → SameJordan ι ι' (V.ρ v.aFrob) (W.ρ v.aFrob)

/-- A trace field working over all finite extensions for all labels of the restriction. -/
def UniformTraceField : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
    ∀ {V}, (X.galRes f).TensorGenerated V → V.TraceField ι E

/-- A field of rationality working over all finite extensions for all Frobenius
Jordan data of labels wherever the restricted member is good. -/
def UniformJordanField : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
    ∀ {V}, (X.galRes f).TensorGenerated V → ∀ v, (X.galRes f).BigGood v →
      JordanOver ι E (V.ρ v.aFrob)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WeightMonodromy

/-- Recognition of individual representations and pairs, including sparse sampling. -/
class RecognitionTheorem : Prop where
  sparse {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.SparseArithmeticBound ι E β → X.Recognized ι E β
  compare {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    {p' : ℕ} [Fact p'.Prime]
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Recognized ι E β → X.SparseSameTrace ι Y ι' →
      X.RecognizedPair ι Y ι'
  -- Consequences
  arithmetic {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.ArithmeticBound ι E β → X.Recognized ι E β
  pair {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    {p' : ℕ} [Fact p'.Prime]
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Recognized ι E β → X.SameTrace ι Y ι' →
      X.RecognizedPair ι Y ι'
  transfer {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    {p' : ℕ} [Fact p'.Prime]
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Recognized ι E β → X.SameTrace ι Y ι' →
      Y.Recognized ι' E β
  galRes {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.Recognized ι E β →
      ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K), (X.galRes f).Recognized ι E β

/-- Subquotients have an integral bound after some individual field extension. -/
class ConstituentFieldTheorem : Prop where
  integralBound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.Recognized ι E β → ∀ {V : FRep (QpBar p) (AbsGal F)},
      V.IsSubquotient X →
      ∃ D, V.IntegralBound ι D β

/-- Matching of simple constituents. -/
class ConstituentTheorem : Prop extends ConstituentFieldTheorem where
  compareConstituents {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    {p' : ℕ} [Fact p'.Prime]
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Recognized ι E β → X.SameTrace ι Y ι' →
      ∀ {V : FRep (QpBar p) (AbsGal F)}, V.Simple → V.IsSubquotient X →
        ∃ W : FRep (QpBar p') (AbsGal F), W.Simple ∧ W.IsSubquotient Y ∧ V.SameTrace ι W ι'

/-- Matching of labels, fields individually. -/
class LabelTheorem : Prop extends RecognitionTheorem, ConstituentTheorem where
  field {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.Recognized ι E β → ∀ {V}, X.TensorGenerated V →
      ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ V.TraceField ι D
  compareLabels {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    {p' : ℕ} [Fact p'.Prime]
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'} :
    X.TraceOK → Y.TraceOK → X.Recognized ι E β → X.SameTrace ι Y ι' →
      X.JordanMatch ι Y ι'

/-- Independence of the coefficient prime. -/
class TraceTheorem : Prop extends LabelTheorem where
  uniform {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.Recognized ι E β →
      ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
        ∀ {p' : ℕ} [Fact p'.Prime]
          {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'},
          Y.TraceOK → X.SameTrace ι Y ι' → Y.UniformJordanField ι' D

/-- Reduction of the uniform field question to individual labels for traces. -/
class UniformFieldTheorem : Prop where
  uniform {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p} :
    X.TraceOK →
    (∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
      ∀ {V}, (X.galRes f).TensorGenerated V →
        ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ V.TraceField ι D) →
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ X.UniformTraceField ι D

/-- Power test bound, over the rational base field (input to recognition). -/
class PoweredTrace : Prop where
  bound {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.SparseArithmeticBound ι E β → ∀ v, X.UnramifiedAt v →
      ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ β)

end OAI.NumberTheory.Langlands.WeightMonodromy
