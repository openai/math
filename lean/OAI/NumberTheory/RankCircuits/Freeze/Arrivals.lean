module

public import OAI.NumberTheory.RankCircuits.Freeze.Transit
public import OAI.NumberTheory.RankCircuits.Crystal.Tiltway
public import OAI.NumberTheory.RankCircuits.Freeze.Strips

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]

def Bid (a : (z.Pool s).Aut) (f : z.k.Iris → z.k.Gal → ActorMat z.E) :=
  Low s ∧ ∃ w, z.Fueled s w ∧ z.poolDrive s w = a ∧
    ∀ i : z.k.Iris, z.Stop s i.p → ∀ σ, w i σ = sky (f i σ)

namespace Bid
variable {a b : (z.Pool s).Aut} {f g : z.k.Iris → z.k.Gal → ActorMat z.E}

theorem eq (h : Bid a f) (k : Bid b g)
    (e : ∀ i, z.Stop s i.p → ∀ σ, f i σ = g i σ) : a = b := by
  obtain ⟨l,_,u,rfl,F⟩ := h
  obtain ⟨_,_,v,rfl,G⟩ := k
  refine z.poolDrive_congr l u v ?_
  rintro _ hp i rfl σ
  rw [F i hp,G i hp,e i hp]

theorem mul (h : Bid a f) (k : Bid b g) :
    Bid (a*b) (fun i σ => f i σ * g i σ) := by
  obtain ⟨l,_,u,rfl,F⟩ := h
  obtain ⟨_,_,v,rfl,G⟩ := k
  exact ⟨l,_,fun _ hp => (u _ hp).mul (v _ hp),z.poolDrive_mul l u v,fun i hp σ => by
    rw [Cab.mul_apply,F i hp,G i hp,sky_clone.mul]⟩

theorem commute (h : Bid a f) (k : Bid b g)
    (e : ∀ i, z.Stop s i.p → ∀ σ, f i σ * g i σ = g i σ * f i σ) :
    Commute a b := (h.mul k).eq (k.mul h) e

theorem badge {f} (h : z.Badge a f) : Bid a (fun i _ => f i) := by
  obtain ⟨l,u,c,rfl,e⟩ := h
  refine ⟨l,z.mobile u,c.mobile,rfl,fun i hp σ => ?_⟩
  rw [z.mobile_apply,e i hp]
  rfl

end Bid

variable (l : Low s)
include l

theorem Clearance.bid {U : z.main.branch} (h : Clearance U) {f : z.k.Gal → ActorMat z.E}
    (e : ∀ σ, U σ = sky (f σ)) :
    Bid (inbound s U) (fun _ => f) :=
  ⟨l,_,h.fueled l,rfl,fun _ _ _ => by rw [Cab.branch_apply,e]⟩

theorem Clearance.bid_out {U : z.main.branch} (h : Clearance U) {f : z.k.Gal → ActorMat z.E}
    (e : ∀ σ, U σ = sky (f σ)) :
    Bid (outbound s U) (fun i σ => f (i.up σ)) :=
  ⟨l,_,h.fueled_out l,rfl,fun _ _ _ => by rw [Cab.hiToLo_apply,Cab.branch_apply,e]⟩

namespace Course

variable (C : Course z)

theorem bid : Bid (C.insert s) (fun i σ => dock C.duet C.gamma C.base C.y (i.up σ)) :=
  C.clearance.bid_out l (C.board_apply _)

omit l [PlaceAPI] in
theorem returner_apply (j σ) :
    C.torch.returner j σ = sky ((reel C.duet C.gamma).mat (tilt C.torch.c C.y σ j)) := by
  have e : C.torch.rock (iconst _ j) σ = iconst _ (tilt C.torch.c C.y σ j) := by
    apply arr_ext; intro
    rw [Torch.rock_apply,iconst_apply,iconst_apply]; rfl
  rw [Torch.returner,Torch.branch_apply,e]
  exact spool_vertical ..

@[internal] def dropper (u : ℝˢ) := C.board (C.scaled u)

/-- Ratio from down-pricing. -/
@[internal] def siphon (u : ℝˢ) := clasp C.duet C.gamma C.base (C.scaled u) C.y

/-- Ratio from crossing a shear. -/
@[internal] def cable (j : ℤˢ) := criss C.duet C.gamma C.base (levelC z.E C.level ver) C.y j

theorem chase (street : z.Street s (C.siphon s.a)) :
    C.insert s * z.fChase s C.duet =
      inbound s (C.dropper s.a) * z.poolOp s (C.siphon s.a) :=
  ((C.bid l).mul (Bid.badge (z.sticker_fChase l C.duet).badge)).eq
    (((C.admits_scaled l.1).clearance.bid l (C.board_apply _)).mul
      (Bid.badge (z.badge_poolOp l street))) fun i hp =>
    dock_chase _ _ _ _ _ i C.stringed (z.pool_test l hp)

theorem cross {j} (hj : SmallStep s j) (street : z.Street s (C.cable j)) :
    C.insert s * z.lunge s C.duet j =
      inbound s (C.torch.returner j) * C.insert s * z.poolOp s (C.cable j) :=
  ((C.bid l).mul (Bid.badge (z.sticker_lunge l C.duet j).badge)).eq
    ((((C.torch.returner_clearance l hj).bid l (C.returner_apply j)).mul (C.bid l)).mul
      (Bid.badge (z.badge_poolOp l street))) fun i hp =>
    dock_latch _ _ _ _ _ _ i C.stringed (z.pool_test l hp)

open Harp

theorem commute_pluck {ρ v f} (ne : ρ ≠ C.row)
    (varnish : Varnish z.E (play (pluck (oneRow z.E ρ v) f))) :
    Commute (C.insert s) (z.poolAct s (play (pluck (oneRow z.E ρ v) f))) :=
  (C.bid l).commute (Bid.badge (z.badge_poolAct l varnish))
    fun _ _ _ => dock_pluck _ _ _ _ _ ne _ _

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
