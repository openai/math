module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SilverParade
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.FestivalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CenterClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StockClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.AmberClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinearToleranceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CurrencyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Trade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

/-!
# Silver closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open AG Space Wall Reservoir
open scoped AG.Concrete LatticeModifications.Concrete

theorem silverParade {R : Roster} [R.Valid] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E]
    (S : Shape R) [S.NoAux] (h : S.RankOne) {r} (w : wellspring.Fits r) :
    S.SilverParade r := by
  have := (Concrete.amberFurniture R).2.1
  have := landAPI S
  obtain ⟨ℓ,t⟩ := treasure S h
  intro c
  obtain ⟨d⟩ := Shape.Center.RadiumAPI.nonempty c ℓ
  obtain ⟨blue,amber,fes⟩ := d.bare (t le_rfl d) w
  refine ⟨d.chronicle,blue,amber,fes,?_,rfl,d.tells⟩
  have b := d.chronicle.braided
  intro T n hc
  obtain ⟨m,hm⟩ := (d.latch T n hc).pol.toValid.tolerance
  refine ⟨⟨m+1,Nat.succ_pos _⟩, ?_⟩
  rintro A rfl N anchor port ep
  have loose := hm (N := A.N) (fun i l h => (Nat.le_succ m).trans (N i l h))
  have g := d.glimmer _ _ hc
  have tr : d.chronicle.market.Trade A () n :=
    d.chronicle.trade_of_loose ep @anchor
      (show 0 < (1:ℝ)/4 by norm_num) hc (d.bank _ _ hc) (g.stocked ep.body port) loose
  exact ⟨tr,fun _ => AmberAPI.issues b ⟨hc,loose,g,tr⟩ port ep⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
