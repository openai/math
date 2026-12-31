module

public import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Feeding abaci -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory DG Probe

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι}

/-- Cast rule: packets projected first, versus direct abacus navigation. -/
def Cast.abacus (h : B.Cast)
    {T : Type} [SmallCategory T] {t : Ruler M D T}
    (k : t.Runs B.edict) :
    (B.roll.via (t.pipe B.edict k)).Match ((Abacus.mk B.stamp t).roll B) where
  live p := p
  iso _ _ _ := Iso.refl _
  test i {a b} f u v := (Category.comp_id _).trans <|
    (h.map i (p := t.packet _ k.accepts a) (q := t.packet _ k.accepts b)
      (k.go f) u v).trans (Category.id_comp (((Abacus.mk B.stamp t).roll B).map i f)).symm
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable [CastLaw] [CanvasLaw] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {b : ℕ} {s : Lab.Stencil σ ι}
    {t : Ruler M D (Line ℚ d)}

namespace Production

variable (h : B.Production L b) (m : Seal.Mode)
include h

theorem draws {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {r} (y : Y.Good r) (k : t.Calibrated B.edict s) :
    Light.Draws (B.studio.lamp L m Y k.pencil)
      (((Abacus.mk B.stamp t).roll B).post Y.up)
      ((B.scene L).gen m) :=
  ⟨(h.valid.draws m y k.pencil).some.restrict
    ((h.toStocked.cast.abacus k.toRuns).post _)⟩

theorem feeds [Test.RFLaw] (k : t.Calibrated B.edict s) :
    ((B.scene L).sec m).Feeds (H := B.reader.heart)
      ((B.scene L).gen m) s ((Abacus.mk B.stamp t).roll B) 1 :=
  (h.valid.feeds m k.pencil).restrict (h.toStocked.cast.abacus k.toRuns)

end Production

variable {G : Graph} {f : G.Map B.seeds}
  {a : Abacus M D (Line ℚ d)} {r : ℝ}

theorem Polished.feeds [Test.RFLaw] (h : B.Polished L b) (m : Seal.Mode)
    (k : a.Valid B s r f) :
    ((B.scene L).sec m).Feeds (H := B.reader.heart)
      (((B.scene L).gen m).pre f) s ((a.roll B).pre f) r := by
  obtain ⟨F,p,⟨q⟩⟩ := h.switch k.calibrated.toRuns k.toPlaced
  exact one_mul r ▸ (((h.toProduction.feeds m k.calibrated).pre f).post p k.pos).restrict q

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
