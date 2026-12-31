module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Integral
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave

/-!
# Integrality API

Via volume; does not need height theory.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class HaveIntegral : Prop extends HaveWave where
  motion {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} :
    m.IsLevel → @Wave.Integral G _ _ _ m.toWave
  integral {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Wave.Integral T.K

attribute [instance] HaveIntegral.integral

namespace Tower

variable [HaveIntegral] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

instance (q : LieQuotient T.K) : Wave.Integral q.G :=
  HaveIntegral.motion (Valid.level q)

instance : (L : T.Level) → Wave.Integral L.K
  | .lie q => inferInstanceAs (Wave.Integral q.G)
  | .full => HaveIntegral.integral T

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
