module

public import OAI.NumberTheory.ShaFiniteness.Via.Fit
public import OAI.NumberTheory.ShaFiniteness.Via.Plate
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Squares
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Bounds
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Maps
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Faces

/-!
# Receiving an exact square
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace WCPortal

variable {I : Type} {D : Script} {s : ScoreScale I} {A : I → Cabinet D} {M : Menu}
variable {R : WC D.wt}

structure Receive (P : WCPortal s (fun i => (A i).W) R) (f : s.FitsCabinet A M) where
  slot (t : M) : P.Slot (f.slot t)
  F (w : ℝ) : R.Face
  v (w) : P.cold.Link (fun i => ((A i).V w).obj) (F w).obj
  h (w u) : (P.swing u).TLink (fun i => ((A i).V w).loc u) ((F w).loc u)
  ready (w) : P.frame.Ready (fun i => (A i).V w) (F w) (v w) (h w)

theorem has_receive (P : WCPortal s (fun i => (A i).W) R) (f : s.FitsCabinet A M) :
    Nonempty (P.Receive f) := by
  choose F v h e using fun w => P.frame.has (f.fits_V w)
  exact ⟨fun t => (P.has_slot _ (fun i => (A i).full _) (f.fits_slot t)).some,F,v,h,e⟩

namespace Receive

variable {P : WCPortal s (fun i => (A i).W) R} {f : s.FitsCabinet A M}
variable (L : P.Receive f)

abbrev c (t) := (L.slot t).c

def rhot (t r u) := ((L.slot t).h u).map ((L.slot r).h u)
  (fun i => (A i).rhot (f.atI t i) (f.atI r i) u)

theorem maps {t r : M} (h : r.val.Thin t.val) (u) :
    ((L.slot t).h u).Maps ((L.slot r).h u)
      (fun i => (A i).rhot (f.atI t i) (f.atI r i) u) (L.rhot t r u) :=
  (Swing.TLink.bounded_of_sends ((L.slot t).join u).bound ((L.slot r).join u).bound
    (.of_forall fun i => (A i).rhot_base h u)).maps

variable [R.Sound]

def square : Square D where
  W := R
  menu := M
  slot t := (L.slot t).plate
  full t := (L.slot t).plate_full
  V w := (P.coat (L.ready w)).bundle
  neutral w := (P.pass (L.ready w)).semistable (fun i => (A i).neutral w)
  ev t w := (L.v w).map (L.c t) (fun i => (A i).ev (f.atI t i) w)
  send T w w' := (L.v w).map (L.v w') (fun i => (A i).send T w w')
  res t r := (L.c t).map (L.c r) (fun i => (A i).res (f.atI t i) (f.atI r i))
  rhot := L.rhot
  V_vol w := (L.v w).reads_vol.unique (f.reads_V w)
  slot_vol t := (L.c t).reads_vol.unique (f.reads_slot t)
  surj t :=
    let ⟨w,h⟩ := f.surj t
    ⟨w, (L.v w).surjective' (L.c t) h⟩
  inj t w h := (L.v w).injective (L.c t) (fun i => (A i).inj _ h)
  ev_integral t w :=
    (P.pair (L.ready w) ((L.slot t).ready w)).integral
      (.of_forall fun i => (A i).ev_integral _ w)
  send_integral h w w' hw :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i => (A i).send_integral h hw)
  ev_send t _ h w w' hw := (L.v w).map_square (L.v w') (L.c t) (L.c t)
    (fun i => (A i).ev_send _ h hw)
  radix q d w w' hd hw e := (L.v d).range_inf_range (L.v w) (L.v w')
    (fun i => (A i).radix q hd hw e)
  res_ev {t r} h w := (L.v w).map_triangle (L.c t) (L.c r) (fun i => (A i).res_ev h w)
  res_act {t r} h _ ht := (L.c t).map_square (L.c t) (L.c r) (L.c r)
    (fun i => (A i).res_act h ht)
  rsync {t r} h w w' u := (P.pair ((L.slot t).ready w) ((L.slot r).ready w')).sync
    (L.maps h u) (.of_forall fun i => (A i).rsync h w w' u)
  rhot_base {t r} h u := (L.maps h u).sends ((L.slot t).join u) ((L.slot r).join u)
    (.of_forall fun i => (A i).rhot_base h u)
  rhot_enf {t r} h u := (L.maps h u).sends ((L.slot t).join_enf u) ((L.slot r).join_enf u)
    (.of_forall fun i => (A i).rhot_enf h u)

end Receive
end WCPortal

end OAI.NumberTheory.ShaFiniteness
