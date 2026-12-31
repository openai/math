module

import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# The trivial model
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} (O : Layer S)
    (T : Trait S) (N : Precision S) (m : ℕ)

abbrev seed : Model O T := Stage.trivial (O.reframe T)

def seedSlack : (O.seed T).Slack N m where
  lift x e a h := O.lift _ a x h (T.allowed_nudge _ _ _ _)
  over _ _ _ _ := rfl
  natural f x e a h := (O.map_lift ..).trans (O.lift_congr
    ((T.map_nudge N m f _ _).trans (congrArg (fun t => T.nudge N m t _) (O.t.naturality f x).symm))
    rfl rfl)
  specialize x e a h h₀ := O.lift_congr (by
    change O.t.app x = _ at h₀
    change T.nudge N m (O.t.app x) e = _
    rw [h₀, T.nudge_at_zero,T.input_zero]) rfl rfl

lemma seed_loose : (O.seed T).Loose N := ⟨0,⟨seedSlack ..⟩⟩

variable {O}

lemma Valid.seed_nice [ChartedAPI R.k] [AmpleAPI] [LandAPI S]
    (h : O.Valid) : (O.seed T).Nice where
  layer := h
  charted := h.charted
  proper := PQPProper.of_isIso (𝟙 _)
  iso := show IsoAbove (𝟙 _) O.generic from
    (IsoAbove.univ.mpr inferInstance).mono (Set.subset_univ _)
  dense := show Dense (ptMap (𝟙 _) ⁻¹' O.generic) from by
    simpa only [show ptMap (𝟙 O.space) = id from funext fun _ => ptMap_id _, Set.preimage_id] using h.habit.dense
  ample := ⟨VLine.one _, (Affine.of_isIso (𝟙 _)).quasiAffine.relAmple _⟩
  normal := h.habit.normal

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
