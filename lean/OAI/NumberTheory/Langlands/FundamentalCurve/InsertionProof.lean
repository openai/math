module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.InsertValidity
public import OAI.NumberTheory.Langlands.FundamentalCurve.WallsAPI.BuildAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Base.Returning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI

/-!
# Insertion theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


open Arith Tower

variable [WallsAPI] [LevelSourceAPI] [TowerCompletionAPI] [PersistenceAPI]
  [Base.HaveRelay] [DiagonalAPI] [PlaceBridgeAPI]
  [RankQuotients.{0}] [HaveTiltTrick] [ChargeTensorAPI] [HaveSC]

theorem insertionAPI : InsertionAPI where
  insert := by
    intro B _ _ T _ I J _ U _ z mark hz B' _ _ m p _ d hm
    have := WallsAPI.valid T
    exact Tower.insert d hz B.R.pricing hm
  active := by
    intro B _ _ T _ I J _ U _ z y hz
    have := WallsAPI.valid T
    obtain ⟨_,g⟩ := Base.Valid.exists_good (B := B)
    obtain ⟨B',g',r,hd⟩ := Base.HaveRelay.dense_exists_good U _ (fun _ => g)
    have := g'.valid
    obtain ⟨_,⟨d⟩⟩ := DiagonalAPI.diag r.p
    obtain ⟨f,hf,h,-⟩ := Tower.insert d hz B.R.pricing (r.preserves d)
    exact ⟨f.realization.active y,r,d,h y rfl,hd,hf⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
