module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.Reduction
import OAI.NumberTheory.Langlands.ClassBorel
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime
import OAI.NumberTheory.Langlands.FundamentalCurve.Weil
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave
import OAI.NumberTheory.Langlands.FundamentalCurve.Trace
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLocalLaws.Local
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveNoDiffusionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldAPIClosure
import OAI.NumberTheory.Langlands.GlobalClosure

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

/-- Local parameter theorem closure, including contacts. -/
theorem enoughLocal : EnoughLocal := by
  exact @enoughLocal_of_inputs HavePrimeDistribution.proved haveWeilMap haveWave haveNoDiffusion
    HaveLocalLaws.proved havePicardTrace havePicardWave Wave.fieldAPI
    globalWeilLaws weilLocalization (by intros; infer_instance)

theorem enoughParam : EnoughParam :=
  enoughLocal.toEnoughParam


end OAI.NumberTheory.Langlands.FundamentalCurve
