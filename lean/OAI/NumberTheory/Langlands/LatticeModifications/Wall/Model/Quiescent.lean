module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reindex
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Reply
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Recite
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air

/-!
# Slack at zero and automatic equivariance
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed
namespace Model

variable {M : Model O T}

lemma still {A} (z : M.space A) (N : Precision S) (m : ℕ) :
    T.nudge N m (M.flexBase.app z) 0 = M.input.app z := by
  erw [M.input_eq,T.nudge_zero]

def quiet (M : Model O T) (N : Precision S) (m : ℕ) :
    M.gd.arr ⟶ Crewed.sway T N M.jobLift m where
  app a := ⟨(a.src,0),a.actor,show a.actor.Fits (T.nudge N m _ 0) from
    (still a.src N m).symm ▸ a.fits⟩
  naturality f _ := Reframe.Arrow.ext (Prod.ext rfl (S.map_input_zero f).symm) rfl

structure Crisp (M : Model O T) : Prop where
  grip : M.jobLift.Grip
  thin : M.farm.arrow.job.Thin
  air N m : (vane T N M.jobLift m).job.Thin

lemma arrow_away (M : Model O T) :
    M.farm.arrow.job.param.Away M.jobLift.job.param M.gd.tgt := by
  intro A a h
  have e : M.param.val (M.gd.src.app a) = M.param.val (M.gd.tgt.app a) :=
    M.param.inv (a := a) ⟨rfl,rfl⟩
  change IsUnit (M.param.val (M.gd.tgt.app a))
  rw [← e]; exact h

namespace Crisp

variable {m : ℕ} (x : M.Crisp)
include x

lemma quiet_lift (d : Script T N M.jobLift m) :
    quiet M N m ≫ d.dst = M.gd.tgt := by
  refine x.grip.unique x.thin (M.arrow_away.comp M.jobLift.away) ?_ rfl
  change quiet M N m ≫ d.dst ≫ M.jobLift.map = M.gd.tgt ≫ M.map
  rw [d.over]
  ext _ a : 2
  exact (O.lift_congr (T.nudge_zero N m _) rfl rfl).trans (M.equivariant.act _ _ a.fits).symm

lemma quiet_drift (s : M.Slack N m) :
    quiet M N m ≫ s.drift = M.gd.tgt :=
  x.quiet_lift ⟨_,s.drift_map⟩

lemma slack_zero (s : M.Slack N m)
    {A} (z : M.space A) (a) (h) :
    s.lift z 0 a h = M.act.act a z (still z N m ▸ h) :=
  congrArg (·.app ⟨z,a,still z N m ▸ h⟩) (x.quiet_drift s)

def slack (d : Script T N M.jobLift m) : M.Slack N (m+1) where
  lift z e a h := d.lower.app ⟨(z,e),a,h⟩
  over z e a h := congrArg (·.app ⟨(z,e),a,h⟩) d.lower_map
  natural _ _ _ _ _ := (d.lower.naturality ..).symm
  specialize z e a h hz := by
    have g : a.Fits (M.input.app z) := by
      rw [M.input_eq,hz,T.input_zero]
      rwa [hz,T.nudge_at_zero] at h
    refine Eq.trans ?_ (congrArg (·.app ⟨z,a,g⟩) (x.quiet_lift d))
    refine congrArg d.dst.app (Reframe.Arrow.ext (Prod.ext rfl ?_) rfl)
    change attenuate (R.loss m (M.flexBase.app z)) e = 0
    rw [hz,Ground.loss_zero,Shape.zero_attenuate]

lemma loose (h : Steps T N M.jobLift) : M.Loose N := by
  obtain ⟨_,_,e⟩ := h
  exact ⟨_,⟨x.slack ⟨_,e⟩⟩⟩

variable {Y : Model P T} (y : Y.Crisp)
include y

lemma map {f : O.Map P} (h : f.e = 1) {g} (e : g ≫ Y.map = M.map ≫ f.map) :
    M.act.Equivariant Y.act g ∧ ∃ a : M.Map Y, a.map = g ∧ a.layer = f := by
  have t := eqvt_lift (A := M.act) (Z := Y)
    (X := M.jobLift.job) (Y := P.job) x.thin M.arrow_away y.grip
    (M.equivariant.trans (f.reindex_equivariant h T)) (M.jobLift.away.comp (f.away_job h)) e
  exact ⟨t,toMap f g e t,rfl,rfl⟩

lemma motion (f : M.Map Y) (h : f.layer.e = 1) (s : M.Slack N m) (t : Y.Slack N m)
    {A} (z : M.space A) (e a ha hb) :
    f.map.app (s.lift z e a ha) =
      t.lift (f.map.app z) e (Actor.lower f.layer.le a) hb := by
  have aw : (vane T N M.jobLift m).job.param.Away O.job.param (rocked T N M.jobLift m) :=
    Job.away_of_t _ _ _ (vane_t ..)
  have sq : s.drift ≫ f.map = sweep T N m f.layer h f.over ≫ t.drift := by
    refine y.grip.unique (x.air N m) (aw.comp (f.layer.away_job h)) ?_ ?_
    · rw [Category.assoc, f.over, ← Category.assoc,s.drift_map]
    · rw [Category.assoc,t.drift_map,sweep_rocked]
  exact congrArg (·.app ⟨(z,e),a,ha⟩) sq

end Crisp
end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
