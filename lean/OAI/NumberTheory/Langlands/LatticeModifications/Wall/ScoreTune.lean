module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune

/-!
# Integral families from rational ones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace Scene

@[simp] lemma overTag_residual (i : S.Panel) :
    (residual S F).overTag Q i = Tag.residual R.p Q.B :=
  Tag.map_residual _

variable (S Q) in
def residualHom (i : R.I) :
    Tags.Hom (S.rationalTags Q.ball i) ((residual S F).overTags Q i) where
  base := .id _
  ambient := Frame.of
  square _ := rfl
  tag j := by
    change _ = ((residual S F).overTag Q ⟨i,j⟩).α
    rw [overTag_residual]; rfl
  perm := rfl
  frobA _ := rfl
  frob x := (Frame.frob_of x).symm

end Scene

namespace Shape.Score

def tune (s : S.Score Q.ball) : (Scene.residual S F).Tune Q :=
  fun i => (s i).map (Scene.residualHom S Q i)

variable (s : S.Score Q.ball)

lemma data_tune : s.tune.data = s.data := rfl
lemma close_tune (i) : s.tune.close i = Gauge.map Frame.of (s.close i) := rfl

lemma tune_map {Q' : Osc F} (f : Osc.Hom Q Q') :
    (s.map f.ball).tune = s.tune.map f := by
  refine Scene.Tune.ext rfl (funext fun i => ?_)
  ext
  exact (Frame.map_of f.depthBound _).symm

end Shape.Score
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
