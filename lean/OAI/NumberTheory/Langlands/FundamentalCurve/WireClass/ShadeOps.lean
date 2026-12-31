module

public import OAI.NumberTheory.Langlands.PointDeck
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.GapOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Shade: deck gap on ambient cuts

Cylinder and image operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)
  {X Y : W.N}

abbrev send (f : Mor X Y) (p : (W.ofN X).Cut) : (W.ofN Y).Cut :=
  (R.nGen.map (W.toN.map f)).push p

abbrev right (Y) (p : (W.ofN X).Cut) : (W.ofN (X ⊗ₒ Y)).Cut :=
  (tRight (W.ofN Y).gen).sub p

abbrev left (Y) (p : (W.ofN X).Cut) : (W.ofN (Y ⊗ₒ X)).Cut :=
  (tLeft (W.ofN Y).gen).sub p

variable {p q : (W.ofN X).Cut}

omit [R.NeutralTensor] in section

theorem send_clear (f : Mor X Y) (c : (W.ofN X).Clear p) :
    (W.ofN Y).Clear (W.send f p) := by
  obtain ⟨Z,rfl⟩ := (R.exists_sub_nGen_iff (W.toN X) p).mpr c
  unfold send
  rw [← R.exact_nGen.sub_push]
  exact R.clear_sub_nGen ((W.toN.map f).push Z)

theorem top_clear (Y : W.N) : (W.ofN Y).Clear ⊤ := by
  rw [Bundle.Clear, Bundle.d_top, (W.neutral_ofN Y).deg, EReal.coe_zero]

theorem tensor_clear {r : (W.ofN Y).Cut} (c : (W.ofN X).Clear p) (d : (W.ofN Y).Clear r) :
    (W.ofN (X ⊗ₒ Y)).Clear (p.tensor r) := by
  change ((W.ofN X).tensor (W.ofN Y)).d (p.tensor r) = 0
  rw [Bundle.d_tensor c.asRat d.asRat, c, d, zero_mul, zero_mul, add_zero]

theorem right_clear (Y) (c : (W.ofN X).Clear p) :
    (W.ofN (X ⊗ₒ Y)).Clear (W.right Y p) := by
  rw [right, ← Sb.tensor_top]
  exact W.tensor_clear c (W.top_clear Y)

theorem left_clear (Y) (c : (W.ofN X).Clear p) :
    (W.ofN (Y ⊗ₒ X)).Clear (W.left Y p) := by
  rw [left, ← Sb.top_tensor]
  exact W.tensor_clear (W.top_clear Y) c

end

abbrev boardMap (f : Mor X Y) : Mor (W.board U X).obj (W.board U Y).obj :=
  (W.deck U).H.obj.map ((W.deck U).F.map f)

abbrev boardSend (f : Mor X Y) (u : (W.board U X).Cut) :=
  ((W.board U X).map (W.board U Y) (W.boardMap U f)).push u

abbrev product (X Y : W.N) := (W.board U X).tensor (W.board U Y)

abbrev mergeBoard (X Y : W.N) :
    IsoA (W.product U X Y).obj (W.board U (X ⊗ₒ Y)).obj :=
  (W.deck U).H.obj.iso ((W.deck U).F.mul X Y)

abbrev merge (u : (W.product U X Y).Cut) :=
  ((W.product U X Y).map (W.board U (X ⊗ₒ Y)) (W.mergeBoard U X Y).hom).push u

abbrev frame (X : W.N) := (W.deck U).realize.frame X

theorem frame_cut (u : (W.board U X).Cut) :
    (W.frame U X).cut u = W.showCut U u :=
  (W.deck U).realize.frame_cut _

theorem show_send (f : Mor X Y) (u : (W.board U X).Cut) :
    W.showCut U (W.boardSend U f u) = W.send f (W.showCut U u) := by
  rw [← W.frame_cut, ← W.frame_cut]
  exact ((W.deck U).realize.frame_arrow f).push u

theorem show_merge (u : (W.product U X Y).Cut) :
    W.showCut U (W.merge U u) = ((W.frame U X).tensor (W.frame U Y)).cut u := by
  rw [← W.frame_cut]
  refine (((W.deck U).realize.frame_mul X Y).push u).trans ?_
  let A := W.ofN (X ⊗ₒ Y)
  change (A.map A (aid _)).push _ = _
  erw [Bundle.map_aid, Mor.aid_push]

abbrev boardRight (Y) (u : (W.board U X).Cut) :=
  W.merge U (X := X) (Y := Y) ((tRight (W.board U Y).gen).sub u)

abbrev boardLeft (Y) (u : (W.board U X).Cut) :=
  W.merge U (X := Y) (Y := X) ((tLeft (W.board U Y).gen).sub u)

theorem show_right (Y) (u : (W.board U X).Cut) :
    W.showCut U (W.boardRight U Y u) = W.right Y (W.showCut U u) := by
  rw [boardRight, show_merge, TMap.Plate.rcyl, frame_cut]
  rfl

theorem show_left (Y) (u : (W.board U X).Cut) :
    W.showCut U (W.boardLeft U Y u) = W.left Y (W.showCut U u) := by
  rw [boardLeft, show_merge, TMap.Plate.lcyl, frame_cut]
  rfl

namespace Body

variable {W U} (h : W.Body U)
include h

theorem neutral (X : W.N) : (W.board U X).Neutral where
  deg := ((W.deck U).realize.deg_eq _).symm.trans
    ((R.deg_iso ((W.deck U).realize.ciso X)).trans (W.neutral_ofN X).deg)
  nonpos u := (h.degree u).symm.trans_le ((W.neutral_ofN X).nonpos _)

theorem show_own_send (f : Mor X Y) (hp : W.Has U p) :
    W.showCut U (W.boardSend U f (W.own U p)) = W.send f p := by
  rw [W.show_send, h.show_own hp]

theorem has_send (f : Mor X Y) (hp : W.Has U p) : W.Has U (W.send f p) :=
  h.show_own_send f hp ▸ h.has _

theorem own_send (f : Mor X Y) (hp : W.Has U p) :
    W.own U (W.send f p) = W.boardSend U f (W.own U p) := by
  rw [← h.show_own_send f hp, h.own_show]

theorem spGap_merge (x : W.space U) (u v : (W.product U X Y).Cut) :
    x.spGap _ (W.merge U u) (W.merge U v) = x.spGap (W.product U X Y) u v := by
  have : (W.deck U).H.IsDense := h.good.dense
  exact x.spGap_iso _ (W.mergeBoard U X Y) (Bundle.visible_of_dense _ _)
    (Bundle.visible_of_dense _ _)

theorem show_own_right (Y) (hp : W.Has U p) :
    W.showCut U (W.boardRight U Y (W.own U p)) = W.right Y p := by
  rw [W.show_right, h.show_own hp]

theorem has_right (Y) (hp : W.Has U p) : W.Has U (W.right Y p) :=
  h.show_own_right Y hp ▸ h.has _

theorem own_right (Y) (hp : W.Has U p) :
    W.own U (W.right Y p) = W.boardRight U Y (W.own U p) := by
  rw [← h.show_own_right Y hp, h.own_show]

theorem shade_right (x : W.space U) (Y) (hp : W.Has U p) (hq : W.Has U q) :
    W.shade U x (W.right Y p) (W.right Y q) = W.shade U x p q * (W.board U Y).rank := by
  rw [shade, h.own_right Y hp, h.own_right Y hq, boardRight, boardRight, h.spGap_merge]
  exact x.spGap_right _ (h.see _) (h.see _)

theorem show_own_left (Y) (hp : W.Has U p) :
    W.showCut U (W.boardLeft U Y (W.own U p)) = W.left Y p := by
  rw [W.show_left, h.show_own hp]

theorem has_left (Y) (hp : W.Has U p) : W.Has U (W.left Y p) :=
  h.show_own_left Y hp ▸ h.has _

theorem own_left (Y) (hp : W.Has U p) :
    W.own U (W.left Y p) = W.boardLeft U Y (W.own U p) := by
  rw [← h.show_own_left Y hp, h.own_show]

theorem shade_left (x : W.space U) (Y) (hp : W.Has U p) (hq : W.Has U q) :
    W.shade U x (W.left Y p) (W.left Y q) = W.shade U x p q * (W.board U Y).rank := by
  rw [shade, h.own_left Y hp, h.own_left Y hq, boardLeft, boardLeft, h.spGap_merge]
  exact x.spGap_left _ (h.see _) (h.see _)

theorem clear_own (hp : (W.ofN X).Clear p) : (W.board U X).Clear (W.own U p) :=
  (h.clear_iff _).mp (by rwa [h.show_own (W.clear_has U hp)])

theorem shade_send (x : W.space U) (f : Mor X Y) (cp : (W.ofN X).Clear p) (hq : W.Has U q) :
    W.shade U x (W.send f p) (W.send f q) ≤ W.shade U x p q := by
  rw [shade, h.own_send f (W.clear_has U cp), h.own_send f hq]
  exact x.spGap_push_clear _ (h.neutral _) (h.neutral _) (W.boardMap U f)
    (h.clear_own cp) (h.see _)

end Body
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
