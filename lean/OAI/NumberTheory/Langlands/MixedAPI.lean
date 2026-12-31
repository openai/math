module

public import OAI.NumberTheory.Langlands.CentralLocalAPI
public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Chi

/-!
# Mixed defect interface (mx:defect)

The defect of any geometric coefficient is that of its graded piece in
weight −1.

Other mixed weight interfaces re-exported: `CentralLocal`,
`WeightFiltrationTheory`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

class BlochKato.MixedDefect [PeriodRings] [LocalWDData] : Prop where
  defect_eq_central
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F)) :
    X.dagger.ordL ι T - X.selmerChi T =
      (X.weightGr ι (-1)).ordL ι ∅ - (X.weightGr ι (-1)).hSelmer ∅

namespace FRep.Geometric

export BlochKato.MixedDefect (defect_eq_central)

theorem reduce_order [PeriodRings] [LocalWDData] [_root_.OAI.NumberTheory.Langlands.BlochKato.MixedDefect] [WeightFiltrationTheory]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F)) :
    ∃ V : FRep (QpBar p) (AbsGal F), V.Geometric ∧ V.HasWeight ι (-1) ∧
      X.dagger.ordL ι T - X.selmerChi T = V.ordL ι ∅ - V.hSelmer ∅ :=
  ⟨_, (hX.mixed ι).geometric_gr _, (hX.mixed ι).weight_gr _, hX.defect_eq_central ι T⟩

end FRep.Geometric
end OAI.NumberTheory.Langlands
