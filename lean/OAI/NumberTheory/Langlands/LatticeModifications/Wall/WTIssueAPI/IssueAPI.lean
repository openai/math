module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Honors

/-!
# Any chamber voucher computes the weighted charge
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Ordnance Lamp

class WTIssueAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ReelBase R] [ReelLegend R] [WTProgram R] : Prop where
  honors
    {S : Shape R} {A : Ordnance S} (a : A.WTReady)
    {σ : Type} [Finite σ] {d : Dial S σ} (hd : d.Valid)
    {i : R.I} {j : ℕ} (e : (S.profile i).Aux → ℕ)
    {b} (x : S.Scroll i b)
    {q} {h : Eon.Valid q S b} (le : A.floor ≤ q.l)
    {z} (r : (homePost A d h i Unit).Recipe j (h.legend i e x) z) :
    WTProgram.Honors A d i j e x r.offer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
