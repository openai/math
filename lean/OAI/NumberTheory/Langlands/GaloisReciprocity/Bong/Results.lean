module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Statistic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Circle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Classes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Near

/-! # Package for fixed-scale supplements -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

structure Results [PeriodRings] [LocalWDData] : Prop where
  prime {F : Type} [Field F] [NumberField F] (I : _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar F) : Statistic I.params
  cheb {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsGalois F K] : Counts F K
  near : NearIdentity
  rules {p : ℕ} [Fact p.Prime]
    {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    (ι : QpBar p ≃+* ℂ) (v : FinPlace F) (e : ClosureHom F L) : Rules ι v e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

