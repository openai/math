module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.LevelMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Tower persistence: levels

API for persistence of the tower under strong extension. In applications
one has second countability from the tower theorem on that topic.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Topology

class TowerPersistenceAPI : Prop where
  valid {B B' : Base} [B.Valid] [B'.Valid] (T : Tower B) [T.Valid]
      [SecondCountableTopology T.K] (m : Map B.R B'.R) :
    m.Strong → B.Preserves B' m → (T.map B' m).Valid

theorem Tower.map_valid [TowerPersistenceAPI]
    {B B' : Base} [B.Valid] [B'.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {m : Map B.R B'.R}
    (h : m.Strong) (hp : B.Preserves B' m) :
    (T.map B' m).Valid :=
  TowerPersistenceAPI.valid T m h hp

end OAI.NumberTheory.Langlands.FundamentalCurve
