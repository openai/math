module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTIssueAPI.IssueAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SoundClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Issue

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG AG.Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

namespace Closure
variable (R : Roster)

theorem wt_basic : WTBasicAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact (charged_sound R).basic

theorem wt_inject [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] :
    WTInjectAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact (charged_sound R).inject

theorem wt_issue [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] [ReelBase R] :
    WTIssueAPI R := by
  obtain ⟨_,_,_,_,_,_⟩ := wt_basis R
  rw [Concrete.chosenProgram_eq R]
  exact WT.issue (charged_sound R)

end Closure

namespace Concrete
attribute [scoped instance] Closure.wt_basic Closure.wt_inject Closure.wt_issue
end Concrete
end OAI.NumberTheory.Langlands.LatticeModifications
