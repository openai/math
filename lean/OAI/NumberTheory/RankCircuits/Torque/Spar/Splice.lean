/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Range
public import OAI.NumberTheory.RankCircuits.Torque.Spar.Canvas
public import OAI.NumberTheory.RankCircuits.Torque.Spar.Dinghy
public import OAI.NumberTheory.RankCircuits.Torque.Relay.Handoff
public import OAI.NumberTheory.RankCircuits.Torque.Relay.Packing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


lemma loft_tack (F : Cab z) (g : s.Good gS) (n : NS q) (k x) :
    Loft (tack F s q k x) :=
  ((F.lamp_linen (by xtrop only [g]) n).toLoft.move _).move _

variable [Keeps z] {m : ℕˢ} {D : Rotor z.Spect m}

lemma Fly.splice (r : Fly z s D) (port : F.PortEnd)
    (o : hpOrth F.air.home D.plug)
    (n : NS q) (a : Rig F s D.k) (b : Breeze F s x) (h : Agree s D.k x w)
    (f : hpFree F.air.home w) (g : hpFree D.strip w)
    (zipped : Floats z s (tack F s q D.k x)) :
    Fog 2
      (D.hook F.torch s • tack F s q (D.tail false) (D.plug.take false x))
      (tack F s q (D.tail true) (D.plug.take true x)) := by
  have e := r.wire.send_blur (tack_ramp a b n o) (loft_tack F a.good n _ _)
    (fun _ => loft_tack F a.good n _ _)
  have u := r.hit (fun p _ => spool_per g p) (fun _ => tack_cargo port r.ready n a b h f zipped _) e
  simp only [Rotor.tail,Bit.take_eq,Flag.smul_eq]
  xtrop only [u]
