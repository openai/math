module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFrob
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints

/-!
# The motion criterion on full lifts
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open _root_.OAI.NumberTheory.Langlands.Witt Profile Baton
variable {S}

variable (A m)

private lemma cancel_clutch
    (g : Gauge R.n R.E (WittVector R.p (R.Coord A)))
    (x y : Gauge R.n R.E (Ghost R.p (R.Coord A))) :
    isoJet.pt m (Lats.std _ _ _ (R.Coord A)) (x*(emit g)⁻¹) = isoJet.pt m (Lats.std _ _ _ _) y ↔
    isoJet.pt m (Lats.std _ _ _ (R.Coord A)) x = isoJet.pt m (Lats.std _ _ _ _) (y*emit g) := by
  rw [isoJet.pt_eq_iff,and_iff_right rfl,isoJet.pt_eq_iff,and_iff_right rfl]
  constructor
  · intro h
    rw [← Lats.gauge_witt_std g] at h
    simpa [emit] using (Lats.SameJet.refl _ _ _).mul h
  · intro h
    rw [← Lats.gauge_witt_std (g⁻¹),map_inv] at h
    simpa [emit] using (Lats.SameJet.refl _ _ _).mul h

lemma emit_twistW (g : Gauge R.n R.E (WittVector R.p (R.Coord A))) :
    emit (twistW R A g) = Gauge.ghostFrob 1 R.σ (emit g) := by
  funext i
  apply Units.ext
  apply Matrix.ext; intro j k
  simp [twistW,Gauge.ghostFrob,emit]
  exact (Ghost.map_witt (pfrob _ R.p) ((g (R.σ.symm i)).val j k)).symm

variable {A}
open isoJet

lemma move_iff (x y : S.FullMat A) (g : Pilot R A) (i : R.I) (e) :
    uAtlas.move (S.room m i) (wjet _ (g i)) ((x i).reach R.σ m) e = (y i).reach R.σ m ↔
    (x i).steps.gauge (emit (twistW R A (g i))) = (y i).steps ∧
    isoJet.pt m (Lats.std _ _ _ (R.Coord A)) (emit (twistW R A (g i)) * (x i).finisher) =
    isoJet.pt m (Lats.std _ _ _ (R.Coord A)) ((y i).finisher * emit (g i)) := by
  set z := uAtlas.move (S.room m i) _ ((x i).reach R.σ m) e
  have zb : z.base = ((y i).reach R.σ m).base := by
    unfold z
    rw [uAtlas.base_move,tgt_wjet]; rfl
  have he : ∀ y : S.ret m i (R.Coord A), z.base = y.base →
      (z=y ↔ z.path=y.path ∧ z.clutch=y.clutch) :=
    fun y h => ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun ⟨hp,hc⟩ => returnLeg.ext h hp hc⟩
  have hj : wjet (S.throttle m) (g i) = _ := (ofGauge_pt _ (emit (g i))).symm
  rw [he _ zb]
  unfold z
  rw [uAtlas.path_move_ofGauge _ _ _ hj,uAtlas.clutch_move_ofGauge _ _ _ hj
    (ofGauge_pt _ (x i).finisher).symm,ghostGauge.F_pt, ← emit_twistW]
  rw [tgt_wjet,← Lats.pt_std, ← map_mul,← map_inv,← map_mul, ofGauge_pt]
  unfold VertexData.reach
  dsimp only
  rw [chain.ghost_pt,Chain.pt_bijective.injective.eq_iff,cancel_clutch]

private lemma steer_iff (x y : S.FullMat A) (g : Pilot R A) (e) :
    (S.steer m).act (Pilot.pulse _ g) ((S.seat m).app (S.track m x)) e =
        (S.seat m).app (S.track m y) ↔
    Aligned m x y (fun i => twistW R A (g i)) g := by
  constructor
  · intro he
    have h := fun i => (move_iff m x y g i (congrFun e i)).mp
      (congrFun (congrArg Prod.fst he) i)
    exact ⟨fun i => (h i).1,fun i => (h i).2,congrFun (congrArg Prod.snd he)⟩
  · intro h
    exact Prod.ext (funext fun i => (move_iff m x y g i (congrFun e i)).mpr
      ⟨h.path i,h.clutch i⟩) (funext h.lamp)

variable {m} (h : S.Fits m l)
open Pilot

lemma run_foot_app (x : S.atlas l A) :
    (S.foot m).app ((S.run h).app x) = R.standard.app () :=
  congrArg (·.app x) (S.run_foot h)

private lemma run_jet (x : S.FullMat A) :
    (S.run h).app (jet l x) =
      (S.uTrim m).map (core.proj ..) ((S.seat m).app (S.track m x)) := by
  rw [run,Space.comp_app,bridge_jet,Hom.naturality]

private lemma ready (x : S.FullMat A) (g : Pilot R A) :
    (R.taxi (S.throttle m)).src.app (pulse _ g) =
      (S.foot m).app ((S.seat m).app (S.track m x)) :=
  (pulse_edge _ g).src

private lemma call (x : S.FullMat A) (g : Pilot R A) (e) :
    (S.steer m).act (signal _ g) ((S.run h).app (jet l x)) e =
      (S.uTrim m).map (core.proj ..)
        ((S.steer m).act _ _ (ready x g)) := by
  rw [← GD.Action.act_map]
  exact (S.steer m).act_congr rfl (run_jet h x)

lemma ride {x y : S.FullMat A} {g : Pilot R A}
    (s : Aligned m x y (fun i => twistW R A (g i)) g) (e) :
    (S.steer m).act (signal _ g) ((S.run h).app (jet l x)) e = (S.run h).app (jet l y) := by
  rw [call,(steer_iff m x y g _).mpr s,run_jet]

lemma aligned_of_ride [PerfectRing A R.p]
    {x y : S.FullMat A} {g : Pilot R A} {e}
    (t : (S.steer m).act (signal _ g) ((S.run h).app (jet l x)) e =
      (S.run h).app (jet l y)) :
    Aligned m x y (fun i => twistW R A (g i)) g := by
  rw [call,run_jet] at t
  exact (steer_iff m x y g _).mp (core_inj _ t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
