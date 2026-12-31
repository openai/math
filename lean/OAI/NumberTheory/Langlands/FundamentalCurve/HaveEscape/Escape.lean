module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveEscape.EscapeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.SparkEC
import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.TwoPlaces
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EscapeArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAPI.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level

attribute [local instance]
  HaveTiltTrick.proved HaveSpectrum.proved HaveStabCompat.proved SceneAPI.proved SlopeKit.proved
  EvalPointKit.proved SingleLevelActionAPI.proved rectangleTheory LimitsAPI.proved
  DiagonalAPI.proved

public theorem HaveEscape.proved : HaveEscape := by
  constructor
  intro B _ T _ L
  obtain ⟨F, ht⟩ := Wander.two_places
  obtain ⟨_, he⟩ := B.exists_ec
  obtain ⟨x,hx⟩ := Level.artin_escape (T := T) (F := F) (Wander.spark he)
  obtain ⟨y,rfl⟩ := surjective_restrictPt (artin T F).le_full x
  rw [isCompact_orbit_restrictPt_iff] at hx
  exact ⟨restrictPt L.le_full y, by rwa [isCompact_orbit_restrictPt_iff]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
