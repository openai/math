module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Pose

/-! # Transporting button tests across scenes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape Tune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
         {x : C.Framed} {y : C'.Framed}

/-- Same data, nearby closing frame. -/
def Tether (x : C.Framed) (y : C'.Framed) : Prop :=
  x.data = y.data ∧ ∃ t > 0, ∀ i, Gauge.Congr (F.depth t) (x i).close (y i).close

lemma Tether.self {x y : C.Framed} (h : Tether x y) : x = y := by
  obtain ⟨e,t,ht,c⟩ := h
  have e' : (ofFramed x).data = (ofFramed y).data := e
  have n : Tune.Near (.const t) (ofFramed x) (ofFramed y) := ⟨by rw [e'], c⟩
  exact n.ext (.const ht) e'

lemma Tether.symm (h : Tether x y) : Tether y x :=
  ⟨h.1.symm,h.2.imp fun _ a => ⟨a.1,fun i => (a.2 i).symm⟩⟩

lemma tether_to (C') (x : C.Framed) :
    ∃ y : Scene.Framed C', Tether x y ∧
      ∀ s, C.TagsNear C' s → CrossNear (.const s) x.strings y.strings := by
  obtain ⟨y,e,c,n⟩ := exists_rep_framed C' x
  obtain ⟨t,ht,h⟩ := C.exists_tagsNear C'
  exact ⟨y,⟨funext e,t,ht,fun i => c i t ht h⟩,n⟩

lemma Tether.trans {C'' : Scene S F} {z : C''.Framed} (h : Tether x y) (k : Tether y z) :
    Tether x z := by
  obtain ⟨e,t,ht,c⟩ := h
  obtain ⟨f,s,hs,d⟩ := k
  exact ⟨e.trans f,min t s,lt_min ht hs,fun i =>
    ((c i).mono (F.depth_anti (min_le_left ..))).trans
      ((d i).mono (F.depth_anti (min_le_right ..)))⟩

lemma Tether.cross (h : Tether x y) {s} (k : C.TagsNear C' s) :
    CrossNear (.const s) x.strings y.strings := by
  obtain ⟨z,m,n⟩ := tether_to C' x
  rw [(h.symm.trans m).self]
  exact n s k

lemma Tether.button (h : Tether x y) {z} (hz : ∀ i, ‖z i‖ < 1) :
    Tether (x.button z) (y.button z) := by
  obtain ⟨e,s,hs,c⟩ := h
  obtain ⟨t,ht,ts,b⟩ := Sampling.World.btn_small hz hs
  exact ⟨((ofFramed x).button_data (.const ht) b).trans
    ((congrArg (· * rise z) e).trans ((ofFramed y).button_data (.const ht) b).symm),
    t,ht,fun i => (((ofFramed x).button_near (.const ht) b).close i).symm.trans
      (((c i).mono (F.depth_anti ts)).trans (((ofFramed y).button_near (.const ht) b).close i))⟩

lemma pilot_g_eq {s} (hs : 0 < s) (i : R.I)
    (h : Gauge.Congr (F.depth s) (x i).close (y i).close) :
    x.pilot.badge.g i = y.pilot.badge.g i := by
  rw [Framed.pilot_g,Framed.pilot_g]
  apply Gauge.matrix_injective
  ext e j k
  have := Witt.Frame.red_eq_zero
    (div_pos hs (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))))
    (Gauge.congr_iff.mp h e j k)
  rw [map_sub,sub_eq_zero] at this
  exact congrArg (Witt.Laurent.map _) this

lemma Tether.pilot (h : Tether x y) : x.pilot = y.pilot := by
  obtain ⟨e,s,hs,c⟩ := h
  have d : x.pilot.data = y.pilot.data := congrArg (S.fullAtlasEquiv F.ring).symm e
  exact Pilot.ext d (Badge.ext (by rw [←Pilot.red,←Pilot.red,d])
    (funext fun i => pilot_g_eq hs i (c i)))

lemma Tether.pair (h : Tether x y) {t} (k : C.TagsNear C' t) {z w}
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    C.Near (.const t) (x.button z).strings (x.button w).strings ↔
      C'.Near (.const t) (y.button z).strings (y.button w).strings := by
  have f := (h.button hz).cross k
  have g := (h.button hw).cross k
  exact ⟨fun n => (f.symm.trans (n.crossNear.trans g)).near,
         fun n => (f.trans (n.crossNear.trans g.symm)).near⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
