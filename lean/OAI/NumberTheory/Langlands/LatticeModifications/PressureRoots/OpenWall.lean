module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Pressure admissibility test

Local version (`OpenWall`): the divisor input indicates the region,
with **positive** order the trigger for a test. Global: `Admissible`.
Use actual models. Test starts with the project's weak positivity
cone, used at centers of positive order (and specializations).
Allow passing to any fixed refinement to verify the condition.
Allow limits (perturbation with a fixed weak auxiliary class).
Can iterate these.

A broadly applicable pressure hypothesis.
This file doesn't address availability of the test from sampling /
cutting / Hasse hypotheses; that's treated separately.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Wall AG

variable {R : Roster} {S : Shape R} {A : Ordnance S}

inductive OpenWall : (X : A.Rig) → VDivR X.farm.param → EPicR X.farm.special.gd → Prop
  | seen {X b J} :
      (∀ t : X.farm.param.Touch, 0 < t.eval b → Farm.Mild t J) →
      OpenWall X b J
  | pull {X Y : A.Rig} {b J} (a : X.Arrow Y) :
      OpenWall Y (a.transplant.fee b) (EPicR.pull a.transplant.map J) →
      OpenWall X b J
  | approx {X b J} (M) :
      M ∈ X.farm.special.gd.weak →
      (∀ ε : ℝ, 0 < ε → OpenWall X b (J + ε • M)) →
      OpenWall X b J

def Admissible (X : A.Rig) (J : EPicR X.farm.special.gd) :=
  OpenWall X (VDivR.scalar _) J

namespace Admissible

variable {X Y : A.Rig} {J : EPicR X.farm.special.gd}

lemma pull (a : X.Arrow Y) (h : Admissible Y (EPicR.pull a.transplant.map J)) :
    Admissible X J := by
  refine OpenWall.pull a ?_
  rwa [a.scalar]

lemma anywhere (h : Admissible X J) :
    ∀ b, OpenWall X b J := by
  unfold Admissible at h
  generalize he : VDivR.scalar X.farm.param = c at h
  induction h with
  | seen hv =>
      subst_vars
      exact fun _ => .seen fun t _ => hv t (by rw [Parameter.Touch.eval_scalar]; simp)
  | pull a _ ih =>
      subst_vars
      exact fun _ => .pull a (ih a.scalar.symm _)
  | approx M hw _ ih =>
      exact fun _ => .approx M hw fun ε hε => ih ε hε he _

end Admissible
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
