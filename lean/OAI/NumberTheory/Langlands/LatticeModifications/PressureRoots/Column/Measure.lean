module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Fiducial
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure

/-!
# Measuring column costs

Reader's aid for the calibrated intersection interpretation of the component
masses, using the same vertical special cycle as appears in the exchange push.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column

open AG Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}

/-- Measure at the column. -/
public theorem calibration
    (c : Column X) (ν : A.D.Trace)
    (armed : A.Armed) (forge : A.Forge) (balanced : A.D.Balanced ν)
    (belt : c.C = (A.belt ν).crop X) :
    Fid.Calibrated (Fid.edition S) X.r ν X.M.skiff c.C ∧
    Fid.Oriented X.M.skiff X.M.skiff.current ∧
    ∀ h i x, ptMap X.M.farm.spIncl x = (c.C.row i).center →
      c.mass h i = c.σ * ((X.r.rate ν).cup.app X.M.special.gd X.M.special.map
        (List.replicate S.dim (c.polar h)) (ECy.clip {x} X.M.surge) / S.dim.factorial) := by
  have ca : Fid.Calibrated (Fid.edition S) X.r ν X.M.skiff c.C := by
    rw [belt]
    exact (Fid.fiducial S).2.2.2.2.2.1.belt armed forge balanced X
  have ori : Fid.Oriented X.M.skiff X.M.skiff.current :=
    fun hu hg => ca.valid.facts.eval hu hg
  refine ⟨ca, ori, fun h i x hx => ?_⟩
  have e := (Fid.playbook S).formula ca balanced i x hx ori
    (List.replicate c.C.dim (c.polar h)) (by simp)
  have d : c.C.dim = S.dim := ca.dim
  rw [mass,Farm.Crop.load]
  rw [d] at e ⊢
  refine congrArg (c.σ * ·) ?_
  rw [eq_div_iff_mul_eq (Nat.cast_ne_zero.mpr S.dim.factorial_ne_zero), mul_comm]
  exact e.symm

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
