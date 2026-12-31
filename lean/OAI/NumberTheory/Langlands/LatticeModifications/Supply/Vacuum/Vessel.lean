module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Patch

/-!
# A physical peel and its panels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


/-- A physical peel costing a ray fee tested under known marker x. -/
structure Vessel (T : Tray) (F : Face) (R : ℝ) where
  d : Cell Badge
  p : Ticket
  s : ℕ
  x : Badge
  a : ℝ
  ticket : p ∈ T
  fee : (T.shelf F).Fee s (page p s) d a (bite p s)
  lower : bonus p s ≤ a - d.G.card * bite p s
  upper : a - d.G.card * bite p s ≤ (sheet p s).nDust * bonus p s
  bound : a ≤ (sheet p s).wall R
  below : Below T x d.A
  pos : 0 < R

variable {T : Tray} {F : Face} {R : ℝ}

namespace Vessel
variable (v : Vessel T F R)

abbrev L := page v.p v.s
abbrev h := bite v.p v.s
abbrev pad := sheet v.p v.s
abbrev room := v.pad.room R
abbrev height := v.pad.height R
abbrev wall := v.pad.wall R

structure View (Y : Badges) : Prop where
  face : Y.face ⊆ v.L
  disj : Disjoint Y v.d.A
  grains : ∀ j ∈ v.d.G, Disjoint Y j

abbrev lit (Y : Badges) := Hit T F v.s v.x Y

structure Panel (Y : Badges) : Prop extends v.View Y where
  hit : v.lit Y
  width : UpTo v.wall Y

structure Base (Y : Badges) : Prop extends v.View Y where
  hit : v.lit Y
  width : UpTo v.room Y

lemma active : v.s ∈ F.slots := v.fee.base.active

lemma fits : v.d.Fits T.badges :=
  ⟨v.fee.base.sub,fun _ y => mem_powerset.mpr (v.fee.each _ y).sub,v.fee.disj _⟩

lemma room_pos : 0 < v.room := v.pad.room_pos v.pos

lemma height_pos : 0 < v.height := v.pad.height_pos v.pos

lemma wall_pos : 0 < v.wall := v.pad.wall_pos v.pos

lemma wall_eq : v.wall = v.room + 2*v.height + 1 := rfl

variable {v} {Y Z : Badges}

lemma View.union (a : v.View Y) (b : v.View Z) : v.View (Y ∪ Z) :=
  ⟨by rw [face_union]; exact union_subset a.face b.face,
    disjoint_union_left.mpr ⟨a.disj,b.disj⟩,fun _ y =>
      disjoint_union_left.mpr ⟨a.grains _ y,b.grains _ y⟩⟩

lemma Base.add (a : v.Base Y) (z : v.View Z) (b : Below T v.x Z)
    (d : Disjoint Y Z) (w : UpTo 1 Z) : v.Panel (Y ∪ Z) :=
  ⟨a.toView.union z,a.hit.add b,(a.width.union w d).mono
    (by rw [v.wall_eq]; linarith [v.height_pos])⟩

lemma Base.panel (a : v.Base Y) : v.Panel Y :=
  ⟨a.toView,a.hit,a.width.mono (by rw [v.wall_eq]; linarith [v.height_pos])⟩

lemma Panel.appends (a : v.Panel Y) : (T.shelf F).Appends v.L v.d Y :=
  ⟨a.disj,a.grains,a.hit.lags v.below,a.face⟩

lemma Panel.raised (a : v.Panel Y) : v.lit (Y ∪ v.d.A) := a.hit.add v.below

/-- Raising a context already on ray gives a fee. -/
lemma Panel.fee (a : v.Panel Y) {m} (e : Vacuum.width Y = ray v.L m) (n : 0 ≤ m) :
    (T.shelf F).Fee v.s v.L ⟨Y ∪ v.d.A,v.d.G⟩ (m+v.a) v.h := by

  refine ⟨a.raised.toUnary,v.fee.slots,?_,v.fee.grains,v.fee.each,v.fee.width_grains,?_,?_,
    v.fee.pairs,v.fee.grain_pos,v.fee.surplus.trans_le (le_add_of_nonneg_left n)⟩
  · change Vacuum.width (Y ∪ v.d.A) = _
    rw [width_union a.disj,e,v.fee.width_base,ray_add]
  · intro _ y _ m
    obtain ⟨_,b,g⟩ := v.fee.lags _ y _ m
    exact ⟨_,mem_union_right _ b,g⟩
  · exact fun _ y => disjoint_union_left.mpr ⟨a.grains _ y,v.fee.disj _ y⟩

end Vessel

namespace Rise
variable {X A B : Tokens} {p : Ticket} {s : ℕ} {t : Token}


def vessel (k : Rise T F s p t R X A B) (c : Calendar T F) (r : 0 < R) : Vessel T F R :=
  ⟨T.cell B,p,s,t.pay,price B p s,k.ticket c,k.invoice.fee c k.active,k.invoice.lower c,
    k.invoice.upper c,(k.invoice.price_le c).trans (by
      unfold Pad.wall Pad.room; linarith [(sheet p s).height_pos r]),
    k.pay.below k.balloon c,r⟩

variable (k : Rise T F s p t R X A B) (c : Calendar T F) (r : 0 < R)

lemma base : (k.vessel c r).Base (T.base (X ∪ A)) :=
  ⟨⟨k.face c,T.base_disjoint k.dis,fun _ y => Tray.apart y _⟩,k.hit c,k.width c⟩

lemma old_panel {Y} (y : Y ∈ T.dust (X ∪ A)) :
    (k.vessel c r).Panel (T.base (X ∪ A) ∪ Y) := by
  rw [k.balloon.dust] at y
  obtain ⟨f,w⟩ := (k.capped c).grain c y
  refine (k.base c r).add ⟨f,(Tray.apart y _).symm,?_⟩
    (k.old.dust k.balloon c y) (Tray.apart y _) w
  exact fun _ z => dust_pairs y z (fun e => disjoint_left.mp
    (c.names.dust_disjoint k.old.valid k.disj) y (e.symm ▸ z))

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
