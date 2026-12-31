module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Dictionary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ArchProof
public import OAI.NumberTheory.Langlands.HasseProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Final.PureClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine

/-! Final Hasse theorems over the spines and global étale/Betti inputs. -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Final

open AlgebraicGeometry.Langlands.EtaleTheory Hasse

variable [Cohomology] [FiniteDimensionality] [HodgeTrace] [PeriodRings] [LocalWDData]
  [BettiDecomp]

/-- P8 thm:hasse-parameters and thm:hasse-weil. -/
structure HasseTheorem : Prop where
  archive {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (L : System F E) (σ : E →+* ℂ) (m : ℕ)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) :
    L.Archive σ m ι

variable [GlobalGeometric] [GlobalPure] [GlobalTrace] [PeriodRingFacts]
  [GlobalHodge] [ComponentTrace] [GrComparison] [BarComparison]
  [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Backbone] [ReciprocitySpine] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra]
  [IsobarSatake] [Uniqueness]

theorem hasseTheorem {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    HasseTheorem := by
  let := finiteTransfer
  let := parameterRH T
  exact ⟨fun L σ m => fun ι => L.archive σ m ι (System.fullClaim T.K)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Final
