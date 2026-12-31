module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Persistence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver

/-!
# Persistence of horizontal predicates under tower transport
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Topology

/-- Under strong extension, levels transport, with old cuts equivariantly
embedded in new. -/
class LevelPersistenceAPI : Prop where
  extend {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]
      {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m)
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G] (d : PrimeMotion B.P G) :
    d.IsLevel →
    (d.extend m B'.P).IsLevel ∧
    h.wireEmb.Carries d.D (d.extend m B'.P).D

/-- Persistence, also on completed predicates. -/
class PersistenceAPI : Prop extends LevelPersistenceAPI, TowerPersistenceAPI where
  full {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]
      (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
      {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) :
    h.wireEmb.Carries T.D (T.map B' m).D

variable {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]
    {T : Tower B} [T.Valid] {m : Map B.R B'.R}

namespace Tower

theorem stage_carries [LevelPersistenceAPI] (q : LieQuotient T.K)
    (h : m.Strong) (hp : B.Preserves B' m) :
    h.wireEmb.Carries (T.motion q).D ((T.map B' m).motion q).D :=
  (LevelPersistenceAPI.extend h hp _ (Valid.level q)).2

theorem Level.carries [PersistenceAPI] [SecondCountableTopology T.K]
    (L : T.Level) (h : m.Strong) (hp : B.Preserves B' m) :
    h.wireEmb.Carries L.D ((L.map B' m).D.comp
      (TimeGroup.map (L.isoMap B' m : L.K →ₜ* _)).toMonoidHom) := by
  cases L with
  | lie q => exact stage_carries q h hp
  | full => exact PersistenceAPI.full T h hp

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
