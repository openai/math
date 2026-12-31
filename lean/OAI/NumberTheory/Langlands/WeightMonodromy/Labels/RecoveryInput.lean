module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Labels.Detection
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.Operations

/-!
# Inputs to recovery of the Hodge labels

This isolates the structural requirements of the recovery argument.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Labels

open ArithmeticGeometry.Langlands Extensions

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

local notation "Rep" => FRep (QpBar p) (AbsGal F)

noncomputable def slopes (X : Rep) (v : FinPlace F) (t : Test p) : Multiset ℝ :=
  (X.aFrobRoots v).map (padSlope v.q t.P)

variable [PeriodRings]

structure Laws (X : Rep) : Prop where
  card (τ) : (X.ht τ).card = X.dim
  tensor {Y : Rep} (hY : Y.Geometric) :
    (X.tensor Y).Geometric ∧ ∀ τ, (X.tensor Y).ht τ = (X.ht τ).crossSum (Y.ht τ)
  exterior (m : ℕ) :
    (X.exterior m).Geometric ∧ ∀ τ, (X.exterior m).ht τ = (X.ht τ).exteriorSum m
  extension {K : Type} [Field K] [NumberField K] (i : F →+* K) :
    ∃ Y : FRep (QpBar p) (AbsGal K), Y.Geometric ∧ Y.dim = X.dim ∧
      (∀ τ, Y.ht τ = X.ht (τ.comp i)) ∧
      ∀ᶠ w in splitGenericPlaces K, Y.aFrobRoots w = X.aFrobRoots (w.restrict i)
  integral (he : X.Effective) :
    ∀ᶠ v in splitGenericPlaces F, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x

  attain (he : X.Effective) {τ} (hz : 0 ∈ X.ht τ) :
    ∀ᶠ v in splitGenericPlaces F, ∃ t, v.p = t.q ∧ 0 ∈ slopes X v t
  field (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ᶠ v in splitGenericPlaces F, RootsOver ι E (X.aFrobRoots v)
  cm : ∀ᶠ v in splitGenericPlaces F, ∀ x ∈ X.aFrobRoots v, x ∈ maximalCM (QpBar p)

class RecoveryInput [PeriodRings] : Prop where
  laws {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) : Laws X
  line {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {f : (F →+* QpBar p) → ℤ} {w} (hf : LabelBalanced f w) :
    ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ X.dim = 1 ∧
      (∀ τ, X.ht τ = {f τ}) ∧
      ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q →
        ∀ τ ∈ v.labelFiber t.P, slopes X v t = {(f τ : ℝ)}

end OAI.NumberTheory.Langlands.WeightMonodromy.Labels
