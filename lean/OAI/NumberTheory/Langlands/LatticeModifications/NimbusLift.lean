module

public import OAI.NumberTheory.Langlands.Plaques.Overcast
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall

/-!
# Same rig with a larger plaque algebra

For `force:tail`, testing a height upstairs lets us count as admissible
potentially more heights on the **original** measurements.

The lift preserves all farm data, definitionally; it changes only the
semantics of labels (pullback of readings along the restriction map on Stone
labels). In particular it does not pull back along some refinement in
the Ordnance; however it lets us give admissibility witnesses involving
refinements in the new Ordnance, not necessarily coming from downstairs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall AG

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} {A : Ordnance S}

namespace Wall

/-- An overcast enlargement of the plaques of a setting. -/
structure Setting.Cloud (D : Setting R) where
  plaques : Plaques R.JAll D.D
  overcast : D.plaques.Overcast plaques

protected abbrev Setting.Cloud.refl (D : Setting R) : D.Cloud :=
  ⟨D.plaques, .refl D.plaques⟩

abbrev Setting.Cloud.setting (w : D.Cloud) : Setting R :=
  { D with plaques := w.plaques }

abbrev Reading.upstairs (r : Reading D O) (w : D.Cloud) : Reading w.setting O where
  pick x d := r.pick x (w.overcast.rain d)
  base x d := r.base x _
  map f x d := r.map f x _
  reframe x d := r.reframe x _
  shift x d j := r.shift x _ j
  lc x y := (r.lc x y).preimage w.overcast.continuous_rain
  surj x y e := by
    obtain ⟨d, hd⟩ := r.surj x y e
    obtain ⟨z, rfl⟩ := w.overcast.surjective_rain d
    exact ⟨z, hd⟩

lemma Reading.upstairs_pick_diagram (r : Reading D O) (w : D.Cloud)
    {H : R.Alg} [PerfectRing H R.p] (x : Inspector S H) (d : D.D) :
    (r.upstairs w).pick x (w.plaques.diagram d) = r.pick x (D.plaques.diagram d) := rfl

abbrev Ordnance.upstairs (A : Ordnance S) (w : A.D.Cloud) : Ordnance S :=
  { A with D := w.setting }

/-- Same rig over the larger plaque algebra. -/
abbrev Ordnance.Rig.upstairs (X : A.Rig) (w : A.D.Cloud) : (A.upstairs w).Rig where
  O := X.O
  r := X.r.upstairs w
  M := X.M
  nice := X.nice
  loose := X.loose
  high := X.high

lemma Ordnance.Rig.upstairs_refl (X : A.Rig) :
    X.upstairs (.refl _) = X := rfl

abbrev Ordnance.Rig.Arrow.upstairs {X Y : A.Rig}
    (a : X.Arrow Y) (w : A.D.Cloud) :
    (X.upstairs w).Arrow (Y.upstairs w) where
  map := a.map
  unit := a.unit
  reads := by intro _ _ x d; exact a.reads x (w.overcast.rain d)
  equivariant := a.equivariant

end Wall

namespace PressureRoots

/-- An admissibility witness downstairs is still such upstairs. -/
lemma OpenWall.upstairs {X : A.Rig} {b J} (h : OpenWall X b J) (w : A.D.Cloud) :
    OpenWall (X.upstairs w) b J := by
  induction h with
  | seen h => exact .seen h
  | pull a _ ih => exact .pull (a.upstairs w) ih
  | approx M hw _ ih => exact .approx M hw ih

end PressureRoots
end OAI.NumberTheory.Langlands.LatticeModifications
