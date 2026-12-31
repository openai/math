module

public import OAI.NumberTheory.Langlands.LatticeModifications.Estate

/-!
A crown's seats. No `Fits` required to sit; when fitted the seat is
independent of the frame. Recall measurements (and fees) include
the factor depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

open AG

namespace Wall

variable {R : Roster} {S : Shape R}
  {F : FieldOver R.toGround}

namespace Ordnance.Epoch

variable {A : Ordnance S} (e : A.Epoch)
  {t : unitBall F.K} (ht : 0 < -Real.log ‖t‖)
  (p : Pilot S F) (d : A.D.Stone)
include e ht

theorem carry_measure {X Y : A.Rig} (a : X.Arrow Y) (v) :
    Y.M.measure Y.r t p d (a.transplant.fee v) = X.M.measure X.r t p d v := by
  obtain ⟨y, hy⟩ := (e.unique ht Y p d).exists
  have hx := hy.mono a.map a.reads
  rw [a.unit, PNat.one_coe, pow_one] at hx
  rw [Model.measure_spec ht (e.unique ht Y p d) hy,
    Model.measure_spec ht (e.unique ht X p d) hx,
    LinearMap.smul_apply, LinearMap.smul_apply]
  exact congrArg ((-Real.log ‖t‖) • ·)
    (VDivR.eval_pull _ (hy.touch ht).hx a.farmMap.gdMap a.farmMap.away v)

theorem measure_gauge (X : A.Rig) :
    Parameter.Gauge (-Real.log ‖t‖) (X.M.measure X.r t p d) := by
  obtain ⟨x, hx⟩ := (e.unique ht X p d).exists
  rw [Model.measure_spec ht (e.unique ht X p d) hx]
  exact Parameter.Touch.gauge _ (e.armed.policy.day X).good.toRegular ht.le

end Ordnance.Epoch

/-- Some frame producing prescribed strings, for literal choice in Calls.
Chosen based on the scene itself (not on the Rise nor the Diadem). -/
def Scene.costume (C : Scene S F) (x : C.Strings) : C.Framed :=
  (Scene.strings_surjective x).choose

theorem Scene.costume_strings (C : Scene S F) (x : C.Strings) :
    (C.costume x).strings = x :=
  (Scene.strings_surjective x).choose_spec

end Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Crown

def seat (P : Pilot (g.shape g.base) l.field) (d : (l.setting I).Stone) : k.B.Site where
  eval i := i.1.M.measure i.1.r D.stamp.t P d
  gauge i := k.epoch.measure_gauge D.stamp.positive P d i.1
  compat := by
    rintro i j _ ⟨a,rfl⟩
    exact k.epoch.carry_measure D.stamp.positive P d a

theorem fee_seat (X h v P d) :
    k.fee X h v (k.seat P d) = X.M.measure X.r D.stamp.t P d v :=
  rfl

end Crown

namespace Rise

variable (g)

abbrev stone (z) (x : g.Sites z) : (l.setting I).Stone :=
  letI := (l.setting I).action
  (l.setting I).plaques.diagram (label x)

abbrev costume (z) (x : g.Sites z) : (g.scene g.base z).Framed :=
  (g.scene ..).costume (strings _ x)

end Rise

namespace Crown

/-- Location of a string-pair with label in the crown's orchard. -/
def loc (z) (x : g.Sites z) : k.B.Site :=
  k.seat (g.costume z x).pilot (g.stone z x)

variable {z : g.Tags}

theorem fee_loc (X h v) (x : g.Sites z) :
    k.fee X h v (k.loc z x) =
      X.M.measure X.r D.stamp.t (g.costume z x).pilot (g.stone z x) v :=
  rfl

include k in
theorem cal (hz : D.Fits z) (X : D.Rig) :
    X.M.Calibrated X.r D.stamp.t (g.scene g.base z) :=
  k.epoch.cal (D.stamp.active _ _ _ _ hz) X

theorem fee_read (hz : D.Fits z) (X h v) (x : g.Sites z) :
    k.fee X h v (k.loc z x) =
      X.M.read X.r D.stamp.t (Rise.strings g.base x) (g.stone z x) v := by
  rw [fee_loc, (k.cal hz X).reads _ _ _ (Scene.costume_strings ..)]

theorem seat_eq (hz : D.Fits z) (x : g.Sites z) {w : (g.scene g.base z).Framed}
    (hw : w.strings = Rise.strings g.base x) :
    k.seat w.pilot (g.stone z x) = k.loc z x := by
  apply Bunker.Site.ext
  funext i
  apply LinearMap.ext
  intro v
  change k.fee i.1 i.2 v _ = k.fee i.1 i.2 v _
  erw [fee_seat, fee_read _ hz, (k.cal hz i.1).reads _ _ _ hw]

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
