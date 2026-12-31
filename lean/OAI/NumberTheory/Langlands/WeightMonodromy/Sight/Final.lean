module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Target
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.RiseProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Hop
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Charge
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.MotionClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PermuteClosure
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.Rack.LimitProof
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.Geometry.Langlands.SmoothingClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CabinetClosure
import OAI.NumberTheory.Langlands.EN.LiftGeo.LiftLoss
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.CommonClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.AssemblyClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.EngineClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.SparseClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands Geometry.Langlands

attribute [local instance]
  LMS.centerAPI EN.LiftGeo.solidAPI Thick.foundryAPI
  parallelPlusReady Jets.motionAPI Thread.permuteAPI
  Rack.deleteAPI Rack.limitAPI
  probeReady Rack.transferWorks
  circuitAPI Dawn.common
  Dawn.dawnAPI cabinetReady Panel.bookAPI

open scoped Dawn.Common

theorem sight [EN.Env] : Target := by
  have := riseProof
  exact LaunchTheorem.target sparsePadding Restr.assemblyThm Restr.Packet.engineTheorem
    (launchProof smoothingAPI)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
