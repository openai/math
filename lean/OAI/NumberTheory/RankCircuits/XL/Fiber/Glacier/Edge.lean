module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Anchor
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

/-!
Edge read, in quotient presentation. On the ice (graph) group
this read is equivalent to knowing all channel values on the
standard edge. Its extension to all vectors is a convenience
for linear manipulations; we use symmetry laws only on ice.
-/

variable (q J) in
def moraine : AddSubgroup W where
  carrier := {w | w ∈ J ∧ ∀ D, Channel q J D → D w 1 turn = 0}
  zero_mem' := ⟨J.zero_mem, fun _ hd => hd.zero ..⟩
  add_mem' := by
    rintro v w ⟨hv,ev⟩ ⟨hw,ew⟩
    exact ⟨J.add_mem hv hw, fun D hd => by rw [hd.add hv hw, ev D hd, ew D hd, add_zero]⟩
  neg_mem' := by
    rintro w ⟨hw,ew⟩
    exact ⟨J.neg_mem hw, fun D hd => by rw [hd.neg hw, ew D hd, neg_zero]⟩

variable (q J) in
def edge : W →+ (W ⧸ moraine q J) := QuotientAddGroup.mk' _

lemma edge_zero : edge q J w = 0 ↔
    w ∈ J ∧ ∀ D, Channel q J D → D w 1 turn = 0 :=
  QuotientAddGroup.eq_zero_iff _

lemma edge_eq {v} (hv : v ∈ J) (hw : w ∈ J)
    (e : ∀ D, Channel q J D → D v 1 turn = D w 1 turn) :
    edge q J v = edge q J w := by
  rw [← sub_eq_zero, ← map_sub, edge_zero]
  exact ⟨J.sub_mem hv hw, fun D hd => by rw [hd.sub hv hw, e D hd, sub_self]⟩

lemma Channel.slot_edge (hw : w ∈ J) {D} (hd : Channel q J D) (x hx) :
    D (slot q x hx • w) 1 turn = D w (x⁻¹ * 1) (x⁻¹ * turn) :=
  hd.move w hw _ _ rfl 1 (inertia q).one_mem (by simp) _ _

namespace Anchored

variable (a : Anchored q J)
include a

lemma edge_turn (hw : w ∈ J) :
    edge q J (slot q turn (by simp) • w) = -edge q J w := by
  rw [← map_neg]
  refine edge_eq (a.slot_mem hw ..) (J.neg_mem hw) fun D hd => ?_
  rw [hd.neg hw, hd.slot_edge hw, hd.reverse hw]

lemma edge_split (hw : w ∈ J) (x y) (e : x*y = 1) :
    edge q J (slot q (upper x) (by simp) • w) +
    edge q J (slot q (lower y) (by simp) • w) = edge q J w := by
  rw [← map_add]
  refine edge_eq (J.add_mem (a.slot_mem hw ..) (a.slot_mem hw ..)) hw fun D hd => ?_
  rw [hd.add (a.slot_mem hw ..) (a.slot_mem hw ..),
      hd.slot_edge hw, hd.slot_edge hw, hd.subdivide hw _ _ e]

lemma edge_bow (hw : w ∈ J) (t ht) :
    edge q J (bow q t ht • w) = edge q J w := by
  refine edge_eq (a.bow_mem hw ..) hw fun D hd => ?_
  rw [hd.move w hw _ (kin q (mirror q t)) rfl t ht rfl,
      mirror, kin_diagA, ← map_inv, hd.diagonal hw]

lemma edge_skid (hw : w ∈ J) :
    edge q J (skid q • w) = q.val • edge q J w := by
  rw [← map_nsmul]
  refine edge_eq (a.skid_mem hw) (J.nsmul_mem hw _) fun D hd => ?_
  rw [hd.slide w hw, hd.diagonal hw, hd.nsmul hw]

lemma edge_held (hw : w ∈ J) (held : Held q ⊤ w) : edge q J w = 0 := by
  have u : slot q (upper 1) (by simp) = tab q (upper 1) (by simp) :=
    Duo.ext (by simp [← hereG_kin]) rfl
  have l : slot q (lower 1) (by simp) = tab q (lower 1) (by simp) :=
    Duo.ext (by simp [← hereG_kin]) rfl
  have e := a.edge_split hw 1 1 (one_mul _)
  rw [u, l, held.top, held.top] at e
  exact add_eq_left.mp e

end Anchored

namespace Shelf

include h

lemma edge_detect (hw : w ∈ ice q R C)
    (e : ∀ k hk, edge q (ice q R C) (tab q k hk • w) = 0) : w = 0 := by
  by_contra hw0
  obtain ⟨D, hd, x, y, nz⟩ := h.graph w hw hw0
  refine nz (hd.detect hw ?_ x y)
  intro k hk
  have z := (edge_zero.mp (e k hk)).2 D hd
  rw [tab, hd.slot_edge hw] at z
  exact z

lemma separates (held : Held q ⊤ w) (hc : w ∈ C) (hr : w ∈ R) :
    w = 0 := by
  have hw : w ∈ ice q R C := ⟨hc, held.invisible_of hr⟩
  refine h.edge_detect hw ?_
  intro k hk
  rw [held.top]
  exact h.ice_anchor.edge_held hw held
