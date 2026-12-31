module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Keepsake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir

/-!
# Fleets and air
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed
variable {M : Model O T}

private lemma sp_zero (M : Model O T) {A} (x : M.special.space A) :
    M.flexBase.app (M.spIncl.app x) = (0 : R.Coord A) :=
  (congrArg (O.t.app) x.property).trans x.val.2.property

private lemma carried {m} (s : M.Slack N m) {W : Space R.k}
    (u : W ⟶ sway T N M.jobLift m) (x : W ⟶ M.special.space)
    (e : x ≫ M.spIncl = u ≫ (vane T N M.jobLift m).src) :
    ∃ a, a ≫ M.gd.src = x ≫ M.spIncl ∧ a ≫ M.gd.tgt = u ≫ s.drift := by
  have t {A} (w : W A) : M.flexBase.app (u.app w).src.1 = (0 : R.Coord A) := by
    change M.flexBase.app ((u ≫ (vane T N M.jobLift m).src).app w) = _
    rw [← e]
    exact sp_zero M _
  have fits {A} (w : W A) : (u.app w).actor.Fits (M.input.app (u.app w).src.1) := by
    have h : (u.app w).actor.Fits
        (T.nudge N m (M.flexBase.app (u.app w).src.1) (u.app w).src.2) := (u.app w).fits
    rw [M.input_eq,t,T.input_zero]
    rwa [t,T.nudge_at_zero] at h
  refine ⟨⟨fun w => ⟨_,_,fits w⟩,?_⟩,e.symm,?_⟩
  · intro _ _ f w
    exact Reframe.Arrow.ext (congrArg (·.src.1) (u.naturality f w))
      (congrArg (·.actor) (u.naturality f w))
  · ext _ w : 2
    exact (s.specialize _ _ _ (u.app w).fits (t w)).symm

private lemma modest (p : M.Polarized) : M.jobLift.Modest := by
  obtain ⟨L,a⟩ := p.ample
  exact ⟨p.charted,p.proper,by rw [← O.generic_job]; exact p.iso,
    L.pull (GD.fromDiscrete _ (𝟙 _)) (fun _ _ => id),a⟩

private lemma noble (x : M.Nice) : M.jobLift.Noble :=
  have m := modest x.toPolarized
  ⟨⟨x.charted,x.normal,by rw [← M.generic_job]; exact x.dense⟩,x.proper,m.iso,m.ample⟩

variable [ChartedAPI R.k] [LandAPI S]

lemma nice_of_noble [ClimateAPI S] (x : M.jobLift.Noble) (o : O.Valid) : M.Nice := by
  obtain ⟨L,a⟩ := x.ample
  obtain ⟨V,e,-⟩ := (Model.climate x.toClean o).vertical L
  exact ⟨⟨⟨o,x.charted,x.proper,by rw [O.generic_job]; exact x.iso,
    by rw [M.generic_job]; exact x.dense⟩, V, e.symm ▸ a⟩,x.normal⟩

lemma proveAirAPI [ClimateAPI S] [DeltaAPI R.toGround] [LiftAPI R.toGround] : AirAPI S where
  ready {O} o T N := by
    refine ⟨o.clean,?_, sim T N (.refl O) rfl⟩
    intro Y y
    exact Eventually.of_forall fun m P h =>
      (List.mem_singleton.mp h).symm ▸ vane_fine T N m y.toClean
  modest := modest
  noble := noble
  climate x := Model.climate (noble x).toClean x.layer
  test {_} {T} {N} {M} x m s := by
    have c := (noble x).toClean
    have f := (vane_fine T N m c).link s.drift_map
    refine ⟨f, f.tended c (sway_space T N m (Y := M.jobLift) c.charted).2, ?_⟩
    intro W w u z e
    obtain ⟨a,h,g⟩ := carried s u z e
    obtain ⟨b,h',e',-⟩ := (Model.climate c x.layer).mirrors w a z h.symm
    exact ⟨b,h',e'.trans g⟩
  model {_} {T} {_} {_} o a := by
    obtain ⟨y,h⟩ := aloft_iff.mp a
    obtain ⟨M,rfl,s⟩ := recite (o.theater T) y h
    exact ⟨_,rfl,nice_of_noble y o,s⟩
  map x y _ h _ := x.crisp.map y.crisp h

lemma root_ready [LiftAPI R.toGround] [ClimateAPI S] (o : O.Valid) (T : Trait S)
    (N : Precision S) :
    let M : Model O T := Stage.trivial (O.reframe T)
    M.Nice ∧ M.Loose N := by
  intro M
  have h : M.Nice := nice_of_noble o.clean.root o
  exact ⟨h,h.toValid.loose_of_steps ⟨0, rocked T N M.jobLift 0,rfl⟩⟩

lemma proveSwayAPI [AirAPI S] [ClimateAPI S] [LinkAPI R.toGround]
    [LiftAPI R.toGround] [HeightTransportAPI R.k] [HeightModelAPI R.k] :
    SwayAPI S where
  make := make
  drops := drops
  drops_model := drops_model
  keeps := keeps
  slack f x y e s t := x.crisp.motion y.crisp f e s t

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
