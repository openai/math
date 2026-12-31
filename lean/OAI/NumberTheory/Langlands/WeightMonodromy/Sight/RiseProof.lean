module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Rise
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Launch
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Depot
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Exposure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Common
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.Rack.LimitAPI
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelPlus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitAPI.Circuit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Motion

/-!
# Raw to Rise
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN Thick Restr Restr.Packet

open scoped Dawn.Common

theorem riseProof [Env] [LiftGeo.SolidAPI]
    [FoundryAPI] [Dawn.Common]
    [ParallelPlus] [Jets.MotionAPI] [Thread.PermuteAPI]
    [CircuitAPI] [LMS.CenterAPI.{0}] [Rack.DeleteAPI.{0,0}] [Rack.LimitAPI] :
    Rise where
  build := by
    obtain ⟨c,hc,found⟩ := FoundryAPI.build
    refine ⟨c,hc,?_⟩
    intro _ _ _ K P r hr v ρ σ hσ hg δ hδ
    obtain ⟨S,rfl,h⟩ := obtain_depot v σ hσ
    obtain ⟨L,⟨m⟩⟩ := S.exists_limit
    obtain ⟨A, ds, law, price, hd, agrees⟩ := found r hr S m
    obtain ⟨b, kites, travel⟩ := takeoff h (fun i => hd v i (h i)) agrees hg
    obtain ⟨p, hp⟩ := S.lift m
    choose chip beam using lit h
    obtain ⟨d,run⟩ := runs p.L (m.loc v) chip m.gen S.rate_gen (S.rate_loc v) hδ
    exact ⟨L, A, p, b, d, law, price, kites, run.ready travel beam
      (fun {_ q} s => exposure hp s (admitAction h q))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
