module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough

/-!
# The satellite collar has the right residue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Shape Gauge

namespace FieldOver

variable {G : Ground} {F : FieldOver G} {δ : ℝ} {n : ℕ} {E : Type}

lemma residueFrame_kill (hδ : 0 < δ) {x : F.Frame} (h : x ∈ Tags.depth G.p F.K δ) :
    F.residueFrame x = 0 := by
  rw [residueFrame, RingHom.comp_apply, red_eq_zero_depth hδ h, map_zero]

lemma residueW_kill (hδ : 0 < δ) {x : F.W} (h : x ∈ Tags.integralDepth G.p F.K δ) :
    WittVector.map F.residue.toRingHom x = 0 := by
  rw [← Tags.comap_depth, Ideal.mem_comap] at h
  have e := residueFrame_kill hδ h
  rw [Witt.Frame.algebraMap_eq, residueFrame_of, Laurent.map_of] at e
  exact Laurent.of_injective (e.trans (map_zero _).symm)

lemma residueFrame_congr (hδ : 0 < δ) {x y : Gauge n E F.Frame}
    (h : Congr (Tags.depth G.p F.K δ) x y) :
    Gauge.map F.residueFrame x = Gauge.map F.residueFrame y :=
  congr_bot.mp (h.map _ (fun _ => residueFrame_kill hδ))

lemma residueW_congr (hδ : 0 < δ) {x y : Gauge n E F.W}
    (h : Congr (Tags.integralDepth G.p F.K δ) x y) :
    Gauge.map (WittVector.map F.residue.toRingHom) x =
      Gauge.map (WittVector.map F.residue.toRingHom) y :=
  congr_bot.mp (h.map _ (fun _ => residueW_kill hδ))

end FieldOver

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {δ : ℝ}

open Scene FieldOver

lemma Scene.Tune.badge_eq_of_agrees {C' : Scene S F}
    {x : C.Tune F.osc} {y : C'.Tune F.osc} (hδ : 0 < δ) (h : x.mer.Agrees y.mer δ) :
    x.toFramed.pilot.badge = y.toFramed.pilot.badge := by
  apply Badge.score_injective
  rw [Framed.pilot_score, Framed.pilot_score]
  apply Score.ext
  · rw [Framed.residue_data, Framed.residue_data]
    funext i
    exact Profile.VertexData.ext
      (fun j => residueW_congr hδ ((congr_integral_iff ..).mpr (h.before i j)))
      (residueW_congr hδ ((congr_integral_iff ..).mpr (h.last i)))
  · exact funext fun i => residueFrame_congr hδ ((congr_depth_iff_mer ..).mpr (h.close i))

lemma Shape.Score.residue_tune (s : S.Score F.osc.ball) :
    s.tune.toFramed.residue = s.map F.residue.toRingHom := by
  refine Score.ext (by rw [Framed.residue_data]; rfl) (funext fun i => ?_)
  rw [Framed.residue_close, Score.close_map]
  exact congrArg (Gauge.map · (s.close i)) (show F.residueFrame.comp Witt.Frame.of = _ from
    RingHom.ext F.residueFrame_of)

variable {O : Layer S} {X : Special O} {D : CFF.FunctionField R.k} {T : Finset D.Places}

lemma BG.collar_badge (b : BG X D T) (β : CFF.Branch F.K R.k D.F) (f : C.Framed)
    (hδ : 0 < δ) (h : (Tune.ofFramed f).mer.Agrees (b.backdrop.localTune β).mer δ) :
    f.pilot.badge = (b.center β.w).badge := by
  refine (Tune.badge_eq_of_agrees hδ h).trans ?_
  apply Badge.score_injective
  rw [Framed.pilot_score, Backdrop.localTune, Score.residue_tune, ← Score.map_comp]
  refine Eq.trans ?_ (RootPt.score_map ..).symm
  exact congrArg (Score.map · (b.backdrop.sat β.w))
    (RingHom.ext fun x => F.residue_eq.mpr (D.evalLocal_residue β x))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
