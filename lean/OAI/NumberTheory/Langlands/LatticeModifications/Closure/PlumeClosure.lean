module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Procession
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Wedding
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StockClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.AmberClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CenterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FrillClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CurrencyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MomentClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.EarnAPI.EarnClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.RialtoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.RialtoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.AtlasAPI.AtlasClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.MassAPI.MassClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.WritAPI.WritClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AcceptClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.BevAPI.BevClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Earn.CrossClaim

/-!
# Activation of the Parade
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall
open scoped Concrete AG.Concrete

attribute [local instance]
  Rialto.CourtAPI.proved Rialto.MassAPI.proved Rialto.AtlasAPI.proved Rialto.WritAPI.proved
  Rialto.EarnAPI.proved Clip.pricingAPI Street.api AG.BevAPI.proved

variable {R : Roster}

theorem chest (S : Shape R) (h : S.RankOne) (c : S.Center)
    {r} (w : Reservoir.wellspring.Fits r) :
    ∃ k : c.Chronicle, k.market.Ready r ∧ k.Blue ∧ k.form.Tips c.tileDim := by
  obtain ⟨l,b⟩ := treasure S h
  obtain ⟨d⟩ := Shape.Center.RadiumAPI.nonempty c l
  have t := b le_rfl d
  exact ⟨_,t.ready w,t.blue,d.tips⟩

theorem procession [R.Valid] [MarkActionLaws R.p R.k R.n R.E]
    (S : Shape R) (h : S.RankOne) {r} (w : Reservoir.wellspring.Fits r) :
    S.Procession r ∧ S.Parade r := by
  have := AG.chowField R.k R.p
  have : Rialto.CrossAPI R := Earn.cross R
  obtain ⟨l,b⟩ := treasure S h
  refine Shape.Center.celebration ?_ w
  intro c
  obtain ⟨d⟩ := Shape.Center.RadiumAPI.nonempty c l
  exact ⟨_, d, b le_rfl d⟩

theorem festive [R.Valid] [MarkActionLaws R.p R.k R.n R.E]
    (S : Shape R) (h : S.RankOne)
    {r} (w : Reservoir.wellspring.Fits r) : S.Parade r := by
  exact (procession S h w).2

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
