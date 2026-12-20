/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Gentle
public import OAI.NumberTheory.RankCircuits.SQ.VerBill
public import OAI.NumberTheory.RankCircuits.Lens.StableScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs
open scoped HX.Sizes
variable {x : ℝˢ} (hx : k.f.Mod x) {U : (z.X s).Sub}
    (t : Trim k s x U)

theorem pass_raw {A} (ha : z.ReadyVer k.W A) (u : k.W.Mod ((bronze k s x).d U)) (hx : k.f.Mod x) :
    let V := (z.ver s A).pass U U
    k.W.Mod ((bronze k s x).d V) ∧
      k.W.Mod ((k.read s V).leak ((k.command s A).pass (k.read s U) (k.read s U))) := by
  have b := z.slot_ver_ht (s := s) (by xtrop only [hs]) (x := x) (by xtrop only [hx]) k.worn_base
    (ha.up (by xtrop only))
  obtain ⟨v,r⟩ := hs.release hx u u b (by xtrop only [hs,ha.bound])
  refine ⟨v,?_⟩
  have c := k.carries_ver hs.live x x k.ready_base k.ready_base
    (by xtrop only [ha.mod]) (fun _ _ => ha.ok.flies ..)
  have p := (c.pass U U).trans (k.corr.credit_le ..)
  rw [k.read_slot hs.live x k.ready_base, k.read_slot hs.live x k.ready_base] at p
  unfold command
  xrtrop only [p,r]

include hx t

theorem whole_invariant {a} (ha : NF.Whole a) (m : z.ReadyVer k.W (z.scalar a)) :
    k.f.Tiny (((z.ver s (z.scalar a)).image U).leak U) := by
  let V := (z.ver s (z.scalar a)).pass U U
  let C := (k.command s (z.scalar a)).pass (k.read s U) (k.read s U)
  obtain ⟨v,l⟩ := hs.pass_raw m t.raw hx
  change k.W.Mod ((k.read s V).leak C) at l
  have d : (k.read s V).dim.val / k.len ≤ₐ[k.f.v] (k.read s U).dim.val / k.len := by
    have g : k.f.Tiny ((C.leak (k.read s U)).val / k.len) := gentle t ha
    xrtrop only [l,g,(k.read s V).dim_le_add_leak C,C.dim_le_add_leak (k.read s U)]
  have uv : U ≤ V := le_sup_right
  have e : (z.rad s).hl s V ≤ₐ[k.f.v] (z.rad s).hl s U := by
    xtrop only [d,t.dim,hs.read_lower hx (U := V) v]
  rw [Sub.leak_eq]
  change k.f.Tiny (V.dim - U.dim)
  xrtrop only [hs, e,hs.on.hl_slope_lower (by xtrop only [hs]) uv,Sub.dim_mono uv]

theorem invariant {a} (ha : k.W.Mod (z.price (z.scalar a))) :
    (z.ver s (z.scalar a)).image U ⊆ₐ[k.f] U := by
  obtain ⟨c,w,b,l⟩ := (z.action hs.live).toVertAction.leak_le_whole a (by xtrop only [ha]) U
  have m : z.ReadyVer k.W (z.scalar c) :=
    ⟨z.ok_scalar w, by xtrop only [z.ht_scalar c, b, ha]⟩
  rw [Sub.leAt_eye]
  xrtrop only [l,hs.whole_invariant hx t w m]

theorem stable : z.Stable s k.f U :=
  ⟨(hs.smooth hx t).1, fun _ m => hs.invariant hx t (by xtrop only [m])⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
