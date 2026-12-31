module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Program

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac
open AG AG.Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] {p : Almanac R}

/-- Finite chamber specification on every unary-ready ordnance. -/
def Sound (p : Almanac R) :=
  ∀ ⦃S : Shape R⦄ ⦃A : Ordnance S⦄, A.WTReady → p.Good A

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma Sound.basic (h : p.Sound) :
    letI := p.program
    WTBasicAPI R :=
  letI := p.program
  ⟨fun _ ha => (h ha).state⟩

lemma Sound.inject (h : p.Sound) :
    letI := p.program
    WTInjectAPI R :=
  letI := p.program
  ⟨fun _ ha => (h ha).injectBound⟩

end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
