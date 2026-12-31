module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
import OAI.NumberTheory.Langlands.LatticeModifications.Direction.Pass
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Voucher transport -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Lab Counter

lemma Priced.pass {R R' : Roster} {S : Shape R} {T : Shape R'} {σ τ : Type} [Finite σ]
    [Finite τ] {P : Counter S σ} {Q : Counter T τ} {s j} (h : Priced P s j)
    {f : P.Map Q} (g : f.Good) (p : P.Healthy) (q : Q.Healthy) :
    Priced Q ((g.deskHom q).script s) j := by
  have a : P.dir.Pass Q.dir (.ofRat f.base) (g.deskHom q) :=
    ⟨by simp,by change f.route _ = _; simp [Map.route],g.safe_base,g.safe q p,f.square⟩
  obtain ⟨t,i,r,y,hy,c⟩ := h
  exact ⟨_,i,_,_,a.safe.nn hy,c.pass_old a⟩

lemma carryAPI (G : Ground) [TunnelAPI G] [ChowBM G.k] [Biv (Space G.k)] [ChowCharge G.k]
    [WK.StackAPI G.k] [BMLaws (Space G.k)] [CycleAPI G.k] [ChargeAPI G.k] [EAPI G.k] :
    CarryAPI G where
  carry h e g p q := by
    obtain ⟨x,a,b⟩ := h.witness
    exact ⟨h.priced.pass g p q,_,a.carry e g q,by
      rw [← Node.Roof.pull_charge,← Node.Roof.pull_part,b,Node.Roof.pull_part]⟩
  along h e n g p q := by
    obtain ⟨x,a,b⟩ := h.witness
    exact ⟨h.priced.pass g p q,_,a.along e n g q,by
      rw [← Node.Map.pull_charge,← Node.Map.pull_part,b,Node.Map.pull_part]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
