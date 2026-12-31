module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stage.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Link

/-!
# Lifting through arrows suffices to induce action
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

namespace Crewed

variable {l : ℕ∞} {X : Job R.toGround} {q : X.space ⟶ S.inputs}
  {A : Reframe l q} {Y : X.Lift}

abbrev loft (l : ℕ∞) {X : Job R.toGround} (q : X.space ⟶ S.inputs) :
    Job R.toGround := ⟨Reframe.arrows l q, Reframe.src .. ≫ X.t⟩

def Lofty (S : Shape R) (l : ℕ∞) : Prop :=
  ∀ ⦃X : Job R.toGround⦄, X.Clean → ∀ q : X.space ⟶ S.inputs, (loft (X := X) l q).Clean

structure Theater {X : Job R.toGround} {q : X.space ⟶ S.inputs}
    (A : Reframe l q) : Prop extends X.Clean where
  lofty : Lofty S l
  t_act {B} (a) (x : X.space B) (h) : X.t.app (A.act a x h) = X.t.app x

structure Animation (A : Reframe l q) (Y : X.Lift) where
  dst : Reframe.arrows l (Y.map ≫ q) ⟶ Y.space
  over {B} (u) : Y.map.app (dst.app u) = A.act (A := B) u.actor _ u.fits

namespace Animation
variable (s : Animation A Y)

lemma inputs {B} (u) :
    (Y.map ≫ q).app (s.dst.app u) = (Y.map ≫ q).app (A := B) u.src := by
  rw [comp_app,s.over,A.app_act]
  rfl

abbrev first (_s : Animation A Y) := loft (X := Y.job) l (Y.map ≫ q)


abbrev second := loft (X := s.first) l (Reframe.src .. ≫ (Y.map ≫ q))

def play : s.second.space ⟶ s.first.space where
  app v := ⟨s.dst.app v.src, v.actor, by rw [s.inputs]; exact v.fits⟩
  naturality f v := Reframe.Arrow.ext (s.dst.naturality f v.src) rfl

def blend : s.second.space ⟶ s.first.space where
  app v := ⟨v.src.src, v.actor * v.src.actor, v.fits.mul v.src.fits⟩
  naturality _ _ := Reframe.Arrow.ext rfl (map_mul ..).symm

lemma sq : s.play ≫ s.dst ≫ Y.map = s.blend ≫ s.dst ≫ Y.map := by
  ext _ v : 2
  simp only [comp_app,s.over]
  exact ((A.act_mul _ _ _ v.fits v.src.fits).trans
    (A.act_congr rfl (s.over v.src).symm)).symm

variable [LiftAPI R.toGround] (t : Theater A) (y : Y.Noble)
include t y

lemma action : s.blend ≫ s.dst = s.play ≫ s.dst := by
  have c : s.second.Clean := t.lofty (t.lofty y.toClean _) _
  refine y.unique t.toClean c ?_ rfl (by simpa only [Category.assoc] using s.sq)
  apply Job.away_of_t
  ext _ v : 2
  simp only [comp_app, s.over, t.t_act]
  rfl

lemma unit : Reframe.unit .. ≫ s.dst = 𝟙 _ := by
  refine y.unique t.toClean y.toClean Y.away ?_ rfl
  ext
  rw [comp_app,comp_app,s.over]
  exact A.act_one _

def actionData : Reframe l (Y.map ≫ q) where
  act a x h := s.dst.app ⟨x,a,h⟩
  app_act _ _ _ := s.inputs _
  map_act _ _ _ _ := (s.dst.naturality ..).symm
  act_one x := congrArg (·.app x) (s.unit t y)
  act_mul a b x ha hb := congrArg (·.app ⟨⟨x,b,hb⟩,a,ha⟩) (s.action t y)

def stage : Stage A :=
  ⟨_, Y.map, _, s.actionData t y, Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => s.over _)⟩

end Animation

abbrev playbill (A : Reframe l q) : Link X :=
  ⟨_,A.gd.src,A.gd.tgt⟩

lemma Theater.stage [LiftAPI R.toGround] (t : Theater A)
    (y : Y.Noble) (r : (playbill A).Raises Y) :
    ∃ B : Stage A, (⟨_,B.map⟩ : X.Lift) = Y := by
  let W := loft (X := Y.job) l (Y.map ≫ q)
  let m : W.space ⟶ A.gd.arr :=
    { app := fun u => ⟨Y.map.app u.src, u.actor, u.fits⟩
      naturality := fun f u => Reframe.Arrow.ext (Y.map.naturality f u.src) rfl }
  obtain ⟨j,h⟩ := r (t.lofty y.toClean _) m (fun _ _ => id) (Reframe.src ..) rfl
  let s : Animation A Y := ⟨j, fun u => congrArg (·.app u) h⟩
  exact ⟨s.stage t y,rfl⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
