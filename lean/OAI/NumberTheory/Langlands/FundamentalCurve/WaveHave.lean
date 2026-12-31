module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC

/-!
# Waves of motion groups (§9): interface

Statements for straight transitions (including from the tower),
also giving the compatibility before second countability is invoked.
We include the link to P1's Lie-level waves as actual *data* (`PrimeMotion.toWave`
and the instance on `q.G`): distribution and Lévy measure definitionally;
the frequency component by equality.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

/-- Levels have waves, compatible under straight transitions. -/
class HaveLevelWave : Prop where
  level {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} :
    m.IsLevel → IsLieWave m.retainedᶜ m.law (lieWave m.retainedᶜ m.law)
  laws_level {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} :
    m.IsLevel → @Wave.Laws G _ _ _ m.toWave
  freq_level {R : Arith} {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (m : PrimeMotion P G) (ρ : UDual G) :
    @Wave.freq G _ _ _ m.toWave ρ = modeZ m.retainedᶜ m.law ρ
  transition {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G}
    {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H]
    [MeasurableSpace H] [BorelSpace H] {n : PrimeMotion B.P H} {π : G →ₜ* H} :
    m.IsLevel → n.IsLevel → m.Transition n (TimeGroup.map π) →
      Wave.Pushes m.toWave n.toWave π

/-- Towers have waves agreeing with the level waves. -/
class HaveWave : Prop extends HaveLevelWave, HaveSC where
  laws {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Wave.Laws T.K
  proj {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} {π : T.K →ₜ* G} :
    m.IsLevel → T.Proj m (TimeGroup.map π) → Wave.Pushes T.wave m.toWave π
  tower {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {L M : T.Level} (h : L ≤ M) : Wave.Push (Tower.Level.projOfLE h)

attribute [instance] HaveWave.laws

namespace Tower

section

variable [HaveLevelWave] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

lemma motion_wave (q : LieQuotient T.K) :
    IsLieWave (T.motion q).retainedᶜ (T.motion q).law
      (lieWave (T.motion q).retainedᶜ (T.motion q).law) :=
  HaveLevelWave.level (Valid.level q)

instance (q : LieQuotient T.K) : Wave.Laws q.G :=
  HaveLevelWave.laws_level (Valid.level q)

lemma push_le {q r : LieQuotient T.K} (h : q ≤ r) :
    Wave.Push (LieQuotient.projOfLE h) :=
  HaveLevelWave.transition (Valid.level _) (Valid.level _) (Valid.transition h)

omit [B.Valid] [T.Valid] in
lemma freq_lie (q : LieQuotient T.K) (ρ : UDual q.G) :
    Wave.freq ρ = modeZ (T.motion q).retainedᶜ (T.motion q).law ρ :=
  HaveLevelWave.freq_level _ _

end

variable [HaveWave] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

lemma push (q : LieQuotient T.K) : Wave.Push q.proj :=
  HaveWave.proj (Valid.level q) (proj_motion T q)

instance : (L : T.Level) → Wave.Laws L.K
  | .lie q => inferInstanceAs (Wave.Laws q.G)
  | .full => HaveWave.laws T

lemma Level.push (L : T.Level) : Wave.Push L.proj := HaveWave.tower L.le_full

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
