module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLocalLaws.HaveLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.Assemble
import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlaceExistence

/-!
# Local-parameter results from upstream inputs
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

theorem enoughLocal_of_inputs
    [HavePrimeDistribution] [HaveWeilMap] [HaveWave] [HaveNoDiffusion]
    [HaveLocalLaws] [HavePicardTrace] [HavePicardWave] [Wave.FieldAPI]
    [GlobalWeilLaws] [WeilLocalization]
    (bor : ∀ F : Type, ∀ [Field F] [NumberField F], BorelSpace (IdeleClass F)) :
    EnoughLocal := by
  apply enoughLocal_of_exists
  intro B _ T _
  have := fieldWaveContact T.K
  exact local_existence T.K bor


end OAI.NumberTheory.Langlands.FundamentalCurve
