module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveFront
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Realizable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.WallsAPI.BuildAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI

/-!
# Setup for results on realizable products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

/-- Standard upstream hypotheses. For proofs, not API. -/
class Backdrop : Prop where
  [toTowerPersistenceAPI : TowerPersistenceAPI]
  [toLevelSourceAPI : LevelSourceAPI]
  [toKernelAPI : KernelAPI]
  [toHaveTiltTrick : HaveTiltTrick]
  [toAtlasMapAPI : AtlasMapAPI]
  [toHaveAtlas : HaveAtlas]
  [toWallsAPI : WallsAPI]
  [toHaveSC : HaveSC]

namespace Build

attribute [scoped instance]
  Backdrop.toTowerPersistenceAPI
  Backdrop.toLevelSourceAPI
  Backdrop.toKernelAPI
  Backdrop.toHaveTiltTrick
  Backdrop.toAtlasMapAPI
  Backdrop.toHaveAtlas
  Backdrop.toWallsAPI
  Backdrop.toHaveSC
attribute [scoped instance] WallsAPI.valid Active.front Active.here

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
