module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UnaryFan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Animate

/-!
# Making models with slack by lifting the loose motion
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

structure Script (T : Trait S) (N : Precision S) (Y : O.job.Lift) (m : ℕ) where
  dst : sway T N Y m ⟶ Y.space
  over : dst ≫ Y.map = rocked T N Y m

abbrev TheaterOf (O : Layer S) (T : Trait S) :=
  Theater (X := O.job) (O.reframe T)

variable {Y : O.job.Lift} {m : ℕ}

namespace Script

variable (s : Script T N Y m)

abbrev lines (T : Trait S) (Y : O.job.Lift) :=
  Reframe.arrows O.level (Y.map ≫ O.t ≫ T.input)

lemma gust_silence {A} (x : Y.space A) :
    (gust T N Y m).app (x,0) = (Y.map ≫ O.t ≫ T.input).app x :=
  T.nudge_zero ..

def silence (T : Trait S) (N : Precision S) (Y : O.job.Lift) (m : ℕ) :
    lines T Y ⟶ sway T N Y m where
  app u := ⟨(u.src,0), u.actor, (gust_silence ..).symm ▸ u.fits⟩
  naturality f _ := Reframe.Arrow.ext (Prod.ext rfl (S.map_input_zero f).symm) rfl

def animation : Animation (O.reframe T) Y where
  dst := silence .. ≫ s.dst
  over u := (congrArg (·.app ((silence ..).app u)) s.over).trans
    (O.lift_congr (gust_silence _) rfl rfl)

variable [LiftAPI R.toGround] (t : TheaterOf O T) (y : Y.Noble)

abbrev model : Model O T :=
  s.animation.stage t y

def lower : sway T N Y (m+1) ⟶ Y.space := sink .. ≫ s.dst

omit [LiftAPI R.toGround] in
lemma lower_map : s.lower ≫ Y.map = rocked T N Y (m+1) := by
  rw [lower,Category.assoc,s.over,sink_rocked]

def slack : (s.model t y).Slack N (m+1) where
  lift x e a h := s.lower.app ⟨(x,e),a,h⟩
  over x e a h := congrArg (·.app ⟨(x,e),a,h⟩) s.lower_map
  natural _ _ _ _ _ := (s.lower.naturality ..).symm
  specialize x e a h hx := by
    refine congrArg s.dst.app (Reframe.Arrow.ext (Prod.ext rfl ?_) rfl)
    change attenuate (R.loss m ((s.model t y).flexBase.app x)) e = 0
    rw [hx, Ground.loss_zero, Shape.zero_attenuate]

lemma loose : (s.model t y).Loose N :=
  ⟨_,⟨s.slack t y⟩⟩

end Script

lemma recite [LiftAPI R.toGround] (t : TheaterOf O T) (y : Y.Noble)
    (h : Steps T N Y) :
    ∃ M : Model O T, M.jobLift = Y ∧ M.Loose N := by
  obtain ⟨m,d,e⟩ := h
  exact ⟨_,rfl,Script.loose (Y := Y) ⟨d,e⟩ t y⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
