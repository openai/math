module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTExchangeAPI.ExchangeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Recut.RecutTilt
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac

open AG AG.Space Ordnance

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Crossing R.p R.k R.n R.E]

/-- Finite exchange specification. -/
structure Swings (p : Almanac R) (k : Kollege) : Prop where
  recut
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
    p.Recut A B dA dB z.i j e e E.chart (r.swingChord A B f) g .wall
      id (fun _ => bounded.act z.swingCorr)

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [MarkActionLaws R.p R.k R.n R.E] {p : Almanac R} {k : Kollege}

lemma Swings.api (h : p.Swings k) (v : p.Sound) :
    letI := p.program
    WTExchangeAPI R k := by
  let := p.program
  constructor
  intro S r z A B h' accepted a b m x σ τ ρ fs ft fr dA dB hdA hdB E g f peak j e
  exact (h.recut z A B accepted a b m x hdA hdB peak j e).tilt (v a) (v b) hdA hdB
    (fun _ => MarkCH.act_inject _ z.swingCorr)

end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
