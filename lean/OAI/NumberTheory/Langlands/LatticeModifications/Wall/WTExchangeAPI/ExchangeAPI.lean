module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action

/-!
# Weight tilt API for exchanges
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Ordnance

class WTExchangeAPI (R : Roster) (k : Kollege)
    [BM (Space R.k)] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E]
    [WTProgram R] : Prop where
  tilt
    {S : Shape R} {r : S.Rattle} (z : r.Hot)
    (A : Ordnance S) (B : Ordnance r.dst)
    {h : r.Hdr A} (accepted : k.accept r A h)
    (a : A.WTReady) (b : (B.usingLabels A.D).WTReady)
    (m : r.Match A (B.usingLabels A.D))
    (x : r.Exact A.N)
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    (hdA : dA.Valid) (hdB : dB.Valid)
    {E : A.Edition ρ} {g f} (peak : h.Meets dA dB E g f)
    (j : ℕ) (e : (S.profile z.i).Aux → ℕ) :
    WTProgram.Tilt A B dA dB z.i j e e E.chart (r.swingChord A B f) g .wall
      (MarkCH.act A.D.wtRep z.swingCorr)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
