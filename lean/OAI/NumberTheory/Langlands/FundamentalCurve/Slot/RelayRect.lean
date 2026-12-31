module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.Relay
import OAI.NumberTheory.Langlands.WireSys.Interchange
import OAI.NumberTheory.Langlands.WireSys.RankHom

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot
open scoped Ac
variable {C : Ac} [Tensor C] {X Y Z : C}

section
variable {S : PP C} (T : TensorPP S.toRawPP) {β : Mor Y Z} {J : S.pred Z}

lemma Split.lcyl (hs : Split S.toRawPP β J) (X : C) :
    Split S.toRawPP (X ◁ₐ β) (T.lcyl X J) where
  ker := by rw [← T.lcyl_pre, hs.ker, T.lcyl_bot]
  fills := by
    rw [← T.lcyl_top (Y := Y), ← T.lcyl_map, ← T.lcyl_sup, hs.fills, T.lcyl_top]

lemma Split.cyl (hs : Split S.toRawPP β J) (X : C) :
    Split S.toRawPP (β ▷ₐ X) (T.cyl X J) where
  ker := by rw [← T.cyl_pre, hs.ker, T.cyl_bot]
  fills := by
    rw [← T.cyl_top (X := Y), ← T.cyl_map, ← T.cyl_sup, hs.fills, T.cyl_top]

lemma lcyl_compl {L Q : S.pred Z} (hc : IsCompl L Q) (X : C) :
    IsCompl (T.lcyl X L) (T.lcyl X Q) := by
  constructor
  · rw [disjoint_iff, ← T.lcyl_inf, hc.inf_eq_bot, T.lcyl_bot]
  · rw [codisjoint_iff, ← T.lcyl_sup, hc.sup_eq_top, T.lcyl_top]

omit [Tensor C] in
lemma Split.compl (hs : Split S.toRawPP β J) : IsCompl J (S.map β ⊤) := by
  constructor
  · rw [disjoint_iff, inf_comm, ← S.map_inf_pre, hs.ker, inf_bot_eq, S.map_bot]
  · exact codisjoint_iff.mpr hs.fills

end

variable (S : WireSys C) [S.Independent]

lemma sup_rect (x y : S.pred X) (z : S.pred Z) :
    S.ten.rect (x ⊔ y) z = S.ten.rect x z ⊔ S.ten.rect y z :=
  (S.pair _ _).sup_rect x y z

lemma decompose (x : S.pred X) {L Q : S.pred Z} (h : L ⊔ Q = ⊤) :
    S.ten.cyl Z x ⊔ S.ten.lcyl X Q = S.ten.rect x L ⊔ S.ten.lcyl X Q := by
  have e : S.ten.rect x (L ⊔ Q) = S.ten.rect x L ⊔ S.ten.rect x Q :=
    (S.pair _ _).rect_sup x L Q
  rw [← S.ten.rect_top, ← h, e, sup_assoc, sup_eq_right.mpr (S.ten.rect_le_lcyl x Q)]

lemma strip_Q (x : S.pred X) {L Q : S.pred Z} (hc : IsCompl L Q) :
    (S.ten.cyl Z x ⊔ S.ten.lcyl X Q) ⊓ S.ten.lcyl X L = S.ten.rect x L := by
  rw [decompose S x hc.sup_eq_top, sup_inf_assoc_of_le _ (S.ten.rect_le_lcyl x L),
    (lcyl_compl S.ten hc.symm X).inf_eq_bot, sup_bot_eq]

variable {S}

lemma Split.strip (x : S.pred X) {β : Mor Y Z} {K : S.pred Z} (hs : Split S.toRawPP β K) :
    S.pre (X ◁ₐ β) (S.ten.lcyl X K ⊔ S.ten.cyl Z x) = S.ten.cyl Y x := by
  rw [sup_comm, decompose S x hs.compl.symm.sup_eq_top,
    ← TensorPP.Interchange.right S.interchange, S.ten.rect_top, sup_comm,
    S.toPP.pre_sup_map, (hs.lcyl S.ten X).ker, bot_sup_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
