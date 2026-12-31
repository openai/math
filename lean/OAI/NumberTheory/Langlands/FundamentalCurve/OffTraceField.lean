module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OffLaw.OffTraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
import OAI.NumberTheory.Langlands.FundamentalCurve.OffTraceSub

/-!
# Field wave implies trace law
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [Wave K] [FieldWaveContact K]

theorem sum_nu {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    Measure.sum (nu K ι) = Wave.omegaSub (KF K ι) := by
  rw [← unlambda_lambda (Wave.omegaSub _),
    FieldWaveContact.lambda_eq_sum (Prolong.std K ι), unlambda, withDensity_sum]
  rfl

theorem offLaw_of [FullLocal K] [NuLaw K] [Wave.FieldLaws K]
    (V : HilbRep (TimeGroup K)) [Wave.AllTests V] : OffLaw V where
  nuLaw := inferInstance
  off ι := (sum_nu (K := K) ι).symm ▸ Wave.sub_off _

end OAI.NumberTheory.Langlands.FundamentalCurve
