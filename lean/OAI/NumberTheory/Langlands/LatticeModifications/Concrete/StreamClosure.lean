module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEsplanade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HayClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Mall
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Alfalfa
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watercourse
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlazaClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure

import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure

import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
River closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem windowLaw : S.WindowLaw := by
  have := R.basisTheorem
  have := prove_auxSliceLaw R
  exact ⟨fun x m => S.lookout_canvas m x⟩

attribute [scoped instance] windowLaw

theorem river : S.River := by
  have := R.basisTheorem
  have := angleLawTheorem R
  have := openSurjAPI R.k
  constructor
  · intros; exact S.bridge_course ‹_›
  · intros; exact S.forget_course ‹_›

attribute [scoped instance] river

open Shape Ground

theorem overlookStandard {m l : ℕ} [NeZero m] [NeZero l]
    (h : S.Fits m l) (x : S.FullMat (baseAlg R.k)) :
    (S.bridgeOp h).base (overlook_square x h) =
      (S.plumeOp h.depth).base (prod.isPullback _ _).flip := by
  have := angleLawTheorem R
  have := openSurjAPI R.k
  have := R.basisTheorem
  exact overlook_standard h x

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
