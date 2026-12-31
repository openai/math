module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Poster
public import OAI.NumberTheory.Langlands.ED.Code.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.PosterProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MixtureProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fleet
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LightingLaw.Lighting
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MarinaProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.MarkerFit
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.MarkerFull
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.AerialProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.AwningProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurveyProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API.Closure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.GridClosure

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Torsion Code
set_option autoImplicit false


open scoped BlochKato.Section.Closed

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [Compatible] [SurfaceLaws]

theorem Poster.proved : Poster := by
  have := Random.API.proved
  have := swayLaw
  have := MixtureLaw.proved
  have := Marker.law
  have := Marker.saturation
  have := aerialLaw
  have := awningLaw
  have := surveyLaw
  have := LightingLaw.proved
  have := marina
  have := Fleet.targetLaw
  exact poster

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
