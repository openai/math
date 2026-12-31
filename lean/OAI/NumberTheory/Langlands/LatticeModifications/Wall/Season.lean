module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Hoist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand

/-!
# A season for baking

Geometry on a model of given dimension, inherited by noble refinements.
Here models and modifications can lie over nonseparated layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {X Y : Model O T}

def Shape.sailDim (S : Shape R) : ℕ :=
  S.dim - Fintype.card S.Panel

namespace Model

/-- `d` is the extra dimension beyond the shape. -/
structure Season (X : Model O T) (d : ℕ) : Prop where
  layer : O.Valid
  high : 1 ≤ O.level
  climate : X.farm.Climate
  day : X.farm.Day (S.dim + d)
  proper : PQPProper X.map
  proper_special : PQPProper X.special.map
  pure : PureDim X.space (O.raw + d + 1)
  pure_sp : PureDim X.special.space (O.raw + d)
  dim : DimLE X.space (S.overhead O.level + (S.dim + d : ℕ) + 1)
  dim_sp : DimLE X.special.space (S.overhead O.level + (S.dim + d : ℕ))

namespace Hoist

variable (a : X.Hoist Y)

abbrev lift : Y.farm.job.Lift := ⟨_, a.map⟩

abbrev Noble : Prop := a.lift.Noble

lemma t : a.map ≫ Y.farm.t = X.farm.t := by
  show a.map ≫ Y.map ≫ O.t = _
  rw [← Category.assoc, a.over]
  rfl

lemma lift_job : a.lift.job = X.farm.job :=
  congrArg (Job.mk _) a.t

lemma away : X.farm.job.param.Away Y.farm.job.param a.map :=
  Job.away_of_t _ _ _ a.t

variable {a}

lemma Noble.clean (h : a.Noble) : X.farm.job.Clean :=
  a.lift_job ▸ h.toClean

private lemma noble_eq {G : Ground} {X : Space G.k} {t u : X ⟶ G.line}
    (e : t = u) {Z : Space G.k} {p : Z ⟶ X}
    (h : Job.Lift.Noble (X := ⟨X, t⟩) ⟨_, p⟩) :
    Job.Lift.Noble (X := ⟨X, u⟩) ⟨_, p⟩ := by subst e; exact h

variable [LiftAPI R.toGround]

lemma noble_id (h : X.farm.job.Clean) : (id X).Noble :=
  h.root

lemma Noble.trans (h : a.Noble) {Z : Model O T} {b : Y.Hoist Z}
    (k : b.Noble) (u : Z.farm.job.Clean) : (a.trans b).Noble :=
  Job.Lift.Noble.trans k u (Z := ⟨_, a.map⟩) (noble_eq b.t.symm h)

end Hoist
end Model

class SeasonAPI (S : Shape R) : Prop where
  refine {O : Layer S} {T : Trait S} {X Y : Model O T}
    {d} (h : Y.Season d) {a : X.Hoist Y} (ha : a.Noble) : X.Season d

alias Model.Season.refine := SeasonAPI.refine

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
