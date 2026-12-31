module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Height.HeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Windows
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.HeightClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.SmoothClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.PoleClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Disc

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

attribute [local instance] waveReady PNT.sharpChebotarev PNT.discBound

theorem height_final : Height := by
  exact height

theorem smooth_final : Smooth := by
  exact smooth

theorem detection_final : Detection := by
  exact detection

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
