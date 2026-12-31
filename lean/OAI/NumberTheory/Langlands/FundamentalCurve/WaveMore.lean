module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Tails

/-! Further results on waves of towers. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

/-- Absence of diffusion (§21). -/
class HavePureJump : Prop where
  level {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} :
    m.IsLevel → (lieWave m.retainedᶜ m.law).PureJump
  level_wave {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} :
    m.IsLevel → @Wave.NoDiffusion G _ _ _ m.toWave

/-- Absence of diffusion on the limit. -/
class HaveNoDiffusion : Prop extends HavePureJump where
  tower {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    Wave.NoDiffusion T.K

attribute [instance] HaveNoDiffusion.tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

instance [HavePureJump] (q : LieQuotient T.K) : Wave.NoDiffusion q.G :=
  HavePureJump.level_wave (Tower.Valid.level _)

instance [HaveNoDiffusion] : (L : T.Level) → Wave.NoDiffusion L.K
  | .lie q => inferInstanceAs (Wave.NoDiffusion q.G)
  | .full => HaveNoDiffusion.tower T

/-- Tail bound obtained after the local law. -/
class HaveTails : Prop where
  tower {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    Wave.Tails T.K
  level {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {m : PrimeMotion B.P G} {π : T.K →ₜ* G} :
    m.IsLevel → T.Proj m (TimeGroup.map π) → @Wave.Tails G _ _ _ m.toWave

attribute [instance] HaveTails.tower

instance [HaveTails] (q : LieQuotient T.K) : Wave.Tails q.G :=
  HaveTails.level (Tower.Valid.level _) (T.proj_motion q)

instance [HaveTails] : (L : T.Level) → Wave.Tails L.K
  | .lie q => inferInstanceAs (Wave.Tails q.G)
  | .full => HaveTails.tower T

end OAI.NumberTheory.Langlands.FundamentalCurve
