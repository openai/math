module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Genesis
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI.CloseupFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI.PeelClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI.KilnFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.EmitAPI.EmitClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelWaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.OptimizerClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI.SocketClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI.CameraFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.FurnaceAPI.FurnaceClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI.SamplingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.DepthWidth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Trimming
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.FillBend

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve Fabric.Reed in
theorem GenesisAPI.proved : GenesisAPI := by
  have := ActiveTapeAPI.proved
  have := HaveDiagActual.proved
  have := Arith.HaveCanSpec.proved
  have := Seat.CloseupAPI.proved
  have := Seat.PeelAPI.proved
  have := KilnAPI.proved
  have := EmitAPI.proved
  have := haveScene
  have := haveLevelWave
  have := waveTheory.{0}
  have := KernelAPI.proved
  have := PenaltyAPI.proved
  have := CriterionAPI.proved
  have := SocketAPI.proved
  have := DiagonalAPI.proved
  have := CameraAPI.proved
  have := FurnaceAPI.proved
  have := Surface.SamplingAPI.proved
  have := Arith.EvalSimplex.proved
  have := fillBend
  have : Kit :=
    { tilt := Arith.HaveTiltTrick.proved
      forms := BaseFormCompleteAPI.proved
      active := ActiveAPI.proved
      gamma := GammaAPI.proved
      length := inferInstance
      source := LevelSourceAPI.proved
      raw := Seat.RawAPI.proved
      charge := Arith.ChargeTensorAPI.proved }
  exact assemble Arith.TraceKit.proved (fun L => L.trim Surface.depthAPI)

end OAI.NumberTheory.Langlands.GaloisReciprocity
