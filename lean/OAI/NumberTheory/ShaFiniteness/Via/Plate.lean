module

public import OAI.NumberTheory.ShaFiniteness.Via.Board
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Modify
import OAI.NumberTheory.ShaFiniteness.Via.Flow
import OAI.NumberTheory.ShaFiniteness.FS.Board

/-!
# Receiving a calibrated plate
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace WCPortal

variable {D : Script} {I : Type} {s : ScoreScale I}
variable {W : I → WC D.wt} [∀ i, (W i).Sound] {R : WC D.wt}
variable {t : Stamp}
variable [R.Sound]

namespace Slot

variable {P : WCPortal s W R} {B : ∀ i, Plate D (W i) t} (L : P.Slot B)

theorem stable (X) (hx : ∀ᶠ i in s.filter, (B i).Stable (X i)) :
    L.board.Stable (L.c.cut X) :=
  fun q d =>
    (L.c.cut_map L.c (fun i => (B i).vert (D.pow q d)) X).symm.trans_le
      (L.c.cut_mono' (hx.mono fun _ hi => hi q d))

theorem reads_rate (u X) (hx : ∀ᶠ i in s.filter, (B i).Stable (X i)) :
    s.Reads (fun i => (B i).rate u (X i)) (L.board.rate u (L.c.cut X)) := by
  let U := fun i => (B i).red u (X i)
  have red : (L.h u).sub U = L.board.red u (L.c.cut X) := (L.ready 0).track u X
  have h' : (L.board.flow u).Stable ((L.h u).sub U) :=
    red.symm ▸ L.board.stable_red u (L.stable X hx)
  have hr := Swing.TLink.reads_response (F := fun i => (B i).flow u)
    (fun a => L.maps u (D.rat_lift (D.rat_pow ..)))
    (hx.mono fun i => (B i).stable_red u) h'
  rw [red, R.unit, one_mul] at hr
  exact hr.congr fun i => by rw [(W i).unit, one_mul]; rfl

theorem cal (X) (hx : ∀ᶠ i in s.filter, (B i).Cal (X i)) :
    L.board.Cal (L.c.cut X) :=
  let h := hx.mono fun _ hi => hi.stable
  ⟨L.stable X h, fun u => ((L.reads_rate u X h).congr' (hx.mono fun _ hi =>
    hi.eq u)).unique ((L.c.reads_len X).const_mul _)⟩

def plate : Plate D R t where
  toBoard := L.board
  calibrated := L.c.cut_top ▸ L.cal _ (.of_forall fun i => (B i).calibrated)
  fee_id w w' := L.c.map_id ▸ (P.pair (L.ready w) (L.ready w')).fee
    ((L.c.reads_vol.const_mul _).const_mul _)
    (.of_forall fun i => (B i).fee_id w w')
  fee_pow q w w' d hd hw := (P.pair (L.ready w) (L.ready w')).integral
    (.of_forall fun i => (B i).fee_pow q w w' d hd hw)
  pow_other u _ hq d := (L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) (L.join u) (.of_forall fun i => (B i).pow_other u hq d)
  le_enf u := (L.h u).mono (L.join u) (L.join_enf u) (.of_forall fun i => (B i).le_enf u)
  ram u := (L.h u).mono ((L.join_enf u).down _) (L.join u) (.of_forall fun i => (B i).ram u)

abbrev pass (w) : P.frame.Pass (fun i => (B i).can w) (L.plate.can w) L.c L.h :=
  P.pass (L.ready w)

def sepAlter (w) : (L.pass w).Alter where
  upper i := (B i).enf
  lower := L.enf
  join := L.join_enf
  fin := enf_fin B

theorem plate_full : L.plate.Full where
  rank_vert {T} hp ht := by
    let f := fun i => (B i).vert T
    have hr := L.c.reads_len (fun i => (f i).range)
    rw [L.c.cut_range L.c f] at hr
    exact (hr.congr fun i => (L.full i).rank_vert hp ht).unique (L.c.reads_vol.mul_const _)
  integral h w w' hc :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i => (L.full i).integral h w w' hc)
  integral_pr σ w :=
    ((P.pair (L.ready w) (L.ready w)).modify (L.sepAlter w) (L.sepAlter w)).integral
      (.of_forall fun i => (L.full i).integral_pr σ w)
  enf_maps h u hi := (L.maps u h).sends (L.join_enf u) (L.join_enf u)
    (.of_forall fun i => (L.full i).enf_maps h u hi)
  base_maps h u hi hb := (L.maps u h).sends (L.join u) (L.join u)
    (.of_forall fun i => (L.full i).base_maps h u hi hb)

end Slot
end WCPortal

end OAI.NumberTheory.ShaFiniteness
