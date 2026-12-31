module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sift
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-! # Joint packets closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Emission Supply Face

attribute [local instance]
  DG.roofLaw surfaceLaw gridLaw

theorem interop : Interop := by
  constructor
  intro _ _ _ _ _ P _ _ _ h _ a x
  obtain ⟨_,_,prism,_,_,_,_,literal⟩ := (SurfaceLaw.holds P h a).axis _ .empty
  have r := prism.licit.ready' h.basic prism.stencil
  refine ⟨⟨_,r.ok x,literal.ok x⟩,(r.label x).trans ?_,r.rank _⟩
  rw [Lab.Stencil.label, window_mat, extendTo_self]
  exact zero_add _

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
