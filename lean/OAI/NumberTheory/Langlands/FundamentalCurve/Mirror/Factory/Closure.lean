module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Factory
public import OAI.NumberTheory.Langlands.ED.Code.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Assembly
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.RealGlue
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinTheory.JoinClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Poster.PosterClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SupplyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.CurrencyProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Performance
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.CalibrationTheory.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LoadAPI.LoadClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API.Closure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.GridClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Accelerator.AccelerationClosure

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open ED Code Torsion

open scoped BlochKato.Section.Closed

theorem Factory.proved [Division] [TorsionData] [Phases] [TorsionLaws]
    [PhaseLaws] [Compatible] [UnaryLaws] [SurfaceLaws] :
    Factory := by
  have := Press.PressAPI.proved
  have := Random.API.proved
  have := Spindle.LoadAPI.closure
  have := supply
  have := currency
  have := Loading.proved
  have := Poster.proved
  have := Accelerator.proved
  have := Entangle.JoinTheory.proved.{0}
  have := AlignCal.CalibrationTheory.closed
  exact ⟨fun s l h v b => produce s l h v b (glues v.laws v.ax)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
