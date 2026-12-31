module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Reduction
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Local
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rays
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Mix
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Packing
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.JoinClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.Bose.Closure

/-! # Closure for pulse certification -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT

attribute [local instance]
  inputAPI opticAPI emCoreTheorem shadeJoinAPI Echo.results
  Bose.freshAPI Chain.packingAPI gear rayGear pairGear

public theorem certificationAPI : CertificationAPI := by
  have fine (B : Bank) [B.OK] : Fine B :=
    ⟨⟨inferInstance, finiteAPI _, priceAPI _, tapAPI _, shadeJoinAPI _⟩,
      Echo.Results.api _, Echo.Results.meter _⟩
  have ok (M : Mill) : M.net.dst.OK :=
    InputAPI.zoom_ok (makeBank M.ca) M.Z
  apply reduction
  · intro M
    refine ⟨fun i => fine (makeBank (M.input i)), ?_⟩
    rintro (_|i)
    · exact @fine _ (ok M)
    · exact fine (makeBank (M.ct i))
  · intro M
    have := ok M
    exact M.mixture
  · intro M
    exact Chain.fullPrice M.ca (M.D.rated _ _) M.Z

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
