module

public import OAI.NumberTheory.ShaFiniteness.FS.Plate
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Faces
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Maps
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Maps
import OAI.NumberTheory.ShaFiniteness.FS.Full
import OAI.NumberTheory.ShaFiniteness.Op.Clear

/-!
# Receiving a slot: the Board data
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Tower StagePortal.Swing

namespace WCPortal

variable {D : Script} {I : Type} {s : ScoreScale I}
variable {W : I → WC D.wt} [∀ i, (W i).Sound] {R : WC D.wt}
variable {t : Stamp}

theorem enf_fin (B : ∀ i, Plate D (W i) t) :
    ∀ᶠ u in cofinite, ∀ i, (B i).enf u = (B i).base u := by
  rw [cofinite_finPlace]
  exact (cofinite_unram D.K).mono fun _ h _ i => (B i).enf_eq h

private theorem exists_div {T : D.Bop} (h : T.Rat) (u : FinPlace D.K) :
    ∃ d, T.DivAt u.2 d := by
  choose g _ hg using fun σ => (h σ).exists_divAt
  obtain ⟨d,hb⟩ := (Set.finite_range g).bddAbove
  exact ⟨-d, fun σ => (hg σ _ _).mono (neg_le_neg (hb (Set.mem_range_self _)))⟩

structure Slot (P : WCPortal s W R) (B : ∀ i, Plate D (W i) t) where
  full (i) : (B i).Full
  F : R.Face
  c : P.cold.Link (fun i => (B i).obj) F.obj
  h (u) : (P.swing u).TLink (fun i => (B i).loc u) (F.loc u)
  ready (w) : P.frame.Ready (fun i => (B i).can w) F c h

theorem has_slot (P : WCPortal s W R) (B : ∀ i, Plate D (W i) t)
    (full : ∀ i, (B i).Full) (fit : ∀ w, s.FitsBundle (fun i => (B i).can w)) :
    Nonempty (P.Slot B) := by
  obtain ⟨F,c,h,e⟩ := P.frame.has (fit 0)
  exact ⟨full,F,c,h,fun w => ⟨fit w, e.join, e.track⟩⟩

namespace Slot

variable {P : WCPortal s W R} {B : ∀ i, Plate D (W i) t} (L : P.Slot B)

theorem join (u) : (L.h u).Join (fun i => (B i).base u) (L.F.base u) :=
  (L.ready 0).join u

def enf (u) := (L.h u).lat (fun i => (B i).enf u)

theorem join_enf (u) : (L.h u).Join (fun i => (B i).enf u) (L.enf u) := by
  have b := (L.join u).bound
  refine TLink.Bound.join (b.between (b.down (-t.ram D u.1))
    (.of_forall fun i => (B i).le_enf u) (.of_forall fun i => ?_))
  simpa only [Lat.down_down,add_neg_cancel,Lat.down_zero] using
    Lat.down_mono (-t.ram D u.1) ((B i).ram u)

def action : BAction D L.F.obj where
  act T := L.c.map L.c (fun i => (B i).act T)
  act_one := (congrArg _ (funext fun i => (B i).act_one)).trans L.c.map_id
  act_add h k := (congrArg _ (funext fun i => (B i).act_add h k)).trans (L.c.map_add L.c _ _)
  act_mul h k := (congrArg _ (funext fun i => (B i).act_mul h k)).trans
    (L.c.map_comp L.c L.c _ _)

def hot (u) (T : D.Bop) := (L.h u).map (L.h u) (fun i => (B i).hot u T)

theorem maps (u) {T : D.Bop} (ht : T.Rat) :
    (L.h u).Maps (L.h u) (fun i => (B i).hot u T) (L.hot u T) := by
  obtain ⟨d,hd⟩ := exists_div ht u
  have b := (L.join u).bound
  exact (TLink.bounded_of_sends b (b.down _) (.of_forall fun i =>
    (L.full i).sends_lo ht hd)).maps

variable [R.Sound]

def board : Board D R t where
  toFace := L.F
  toBAction := L.action
  coat w := P.coat (L.ready w)
  enf := L.enf
  enf_fin := (enf_fin B).mono fun u hu => (L.join_enf u).eq (L.join u) (.of_forall hu)
  hot := L.hot
  sync h w w' u := (P.pair (L.ready w) (L.ready w')).sync (L.maps u h)
    (.of_forall fun i => (B i).sync h w w' u)
  pow_pos u _ hd := (L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) (L.join u) (.of_forall fun i => (B i).pow_pos u hd)
  pow_lo u d := (L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) ((L.join u).down _) (.of_forall fun i => (B i).pow_lo u d)

end Slot
end WCPortal

end OAI.NumberTheory.ShaFiniteness
