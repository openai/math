module

public import OAI.NumberTheory.Langlands.Meter.TagFubini
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.WireSys.Interchange
public import OAI.NumberTheory.Langlands.TensorPP.PPBasic
public import OAI.NumberTheory.Langlands.RankPP.RankLip
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Wire tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open MeasureTheory Filter
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} [S.Independent]
  {X Y Z : C} {Ω : Type*} [MeasurableSpace Ω]
  {m : S.Label X Ω}

-- Use m.tag (S.pair X Y) x, m.IsTag (S.pair X Y) x a

namespace IsTag

variable {x : Ω → S.pred Y} {a}

theorem wire_map (hx : m.IsTag (S.pair X Y) x a) (f : Mor Y Z) :
    m.IsTag (S.pair X Z) (fun t ↦ S.map f (x t)) (S.map (X ◁ₐ f) a) :=
  hx.transfer_sup _ _ (S.continuous_map _) (S.continuous_map _)
    (S.map_sup _) .rfl (fun _ _ b ↦ TensorPP.Interchange.right S.interchange f _ b)

/-- Uniqueness of the preimage tag by mapping forward. It suffices to know
the image (tag of inf with range) and that kernel is included. -/
private theorem eq_wire_pre (hx : m.IsTag (S.pair X Y) x a) {b} (f : Mor Z Y)
    (hy : m.IsTag (S.pair X Z) (fun t ↦ S.pre f (x t)) b) :
    S.pre (X ◁ₐ f) a = b := by
  have ker : S.pre (X ◁ₐ f) ⊥ ≤ b := by
    have h : (S.pair X Z).right (S.pre f ⊥) ≤ b :=
      ((m.isTag_const _ _).le_iff hy).mpr (.of_forall fun _ ↦ S.pre_mono f bot_le)
    simpa only [WireSys.pair_right_apply,TensorPP.lcyl_pre,TensorPP.lcyl_bot] using h
  have im : S.map (X ◁ₐ f) b = S.map (X ◁ₐ f) (S.pre (X ◁ₐ f) a) := by
    rw [S.map_pre]
    exact ((hy.wire_map f).eq_iff (((m.isTag_top _).wire_map f).inf hx)).mpr
      (.of_forall fun t ↦ S.map_pre f (x t))
  exact (S.pre_map_of_le (S.pre_mono _ bot_le)).symm.trans
    ((congrArg _ im.symm).trans (S.pre_map_of_le ker))

theorem wire_pre (hx : m.IsTag (S.pair X Y) x a) (f : Mor Z Y) :
    m.IsTag (S.pair X Z) (fun t ↦ S.pre f (x t)) (S.pre (X ◁ₐ f) a) :=
  hx.transfer _ _ (S.continuous_pre _) (S.continuous_pre _) .rfl (fun u ↦
    (m.isTag_simpleTag _ u).eq_wire_pre f (m.isTag_simpleTag _ (u.map (S.pre f))))

theorem wire_iso (hx : m.IsTag (S.pair X Y) x a) (e : IsoA X Z) :
    (m.iso e).IsTag (S.pair Z Y) x (S.map (e.hom ▷ₐ Y) a) :=
  hx.push (S.rankIso e) (RankHom.id _) (S.rankIso (e.tensor (.refl Y))) (S.interchange e.hom)

theorem emb {T : WireSys C} [T.Independent] (hx : m.IsTag (S.pair X Y) x a) (f : S.Emb T) :
    (f.label m).IsTag (T.pair X Y) (fun t ↦ f (x t)) (f a) :=
  hx.push (f.rankHom _) (f.rankHom _) (f.rankHom _) f.app_rect

section Helpers

variable {P : PP C} (T : TensorPP P.toRawPP)

private theorem la (p : P.pred X) (Y Z : C) :
    P.map (tAssoc Y Z X).hom (T.lcyl (Y ⊗ₒ Z) p) = T.lcyl Y (T.lcyl Z p) := by
  rw [TensorPP.lcyl, ← T.cyl_assoc, ← P.map_seq, ← P.map_seq]
  rw [tHexagon, P.map_seq, ← T.cyl_map, P.map_seq]
  change P.map _ (T.cyl12 Z (T.lcyl Y p)) = T.lcyl Y (P.map (tBraid X Z).hom (T.cyl Z p))
  rw [T.lcyl_map,T.lcyl_cyl_eq]

private theorem ra (p : P.pred X) (q : P.pred Y) (r : P.pred Z) :
    P.map (tAssoc X Y Z).hom (T.rect (T.rect p q) r) = T.rect p (T.rect q r) := by
  unfold TensorPP.rect
  rw [T.cyl_inf, P.map_hom_inf, P.map_hom_inf, T.cyl_assoc, inf_assoc, la,
    T.lcyl_inf, T.lcyl_cyl_eq]
  rfl

end Helpers

theorem wire_cyl (hx : m.IsTag (S.pair X Y) x a) (Z : C) :
    m.IsTag (S.pair X (Y ⊗ₒ Z)) (fun t ↦ S.ten.cyl Z (x t)) (S.ten.cyl12 Z a) := by
  rw [← m.push_id]
  refine hx.push _ (S.rankCyl Z) (S.rankCyl12 Z) ?_
  intro p q
  change S.ten.cyl12 Z (S.ten.rect p q) = S.ten.rect p (S.ten.cyl Z q)
  unfold TensorPP.cyl12 TensorPP.rect
  rw [S.ten.cyl_inf, S.map_hom_inf, S.ten.cyl_assoc, S.ten.lcyl_cyl_eq]
  rfl

theorem wire_lcyl (hx : m.IsTag (S.pair X Y) x a) (Z : C) :
    m.IsTag (S.pair X (Z ⊗ₒ Y)) (fun t ↦ S.ten.lcyl Z (x t)) (S.ten.cyl13 Z a) :=
  (hx.wire_cyl Z).wire_map (tBraid ..).hom

theorem lcyl_label (hx : m.IsTag (S.pair X Y) x a) (Z : C) :
    (m.lcyl Z).IsTag (S.pair (Z ⊗ₒ X) Y) x
      (S.map (tAssoc ..).inv (S.ten.lcyl Z a)) := by
  refine hx.push _ (RankHom.id _) ((S.rankIso (tAssoc ..).symm).comp (S.rankLCyl Z)) ?_
  intro p q
  change S.map (tAssoc ..).inv (S.ten.lcyl Z (S.ten.rect p q)) =
    S.ten.rect (S.ten.lcyl Z p) q
  rw [← S.ten.top_rect, ← ra, S.map_inv_hom, S.ten.top_rect]

theorem cyl_label (hx : m.IsTag (S.pair X Y) x a) (Z : C) :
    (m.cyl Z).IsTag (S.pair (X ⊗ₒ Z) Y) x
      (S.map (tAssoc ..).inv (S.ten.cyl13 Z a)) := by
  refine hx.push _ (RankHom.id _) ((S.rankIso (tAssoc ..).symm).comp (S.rankCyl13 Z)) ?_
  intro p q
  change S.map (tAssoc ..).inv (S.ten.cyl13 Z (S.ten.rect p q)) =
    S.ten.rect (S.ten.cyl Z p) q
  unfold TensorPP.cyl13 TensorPP.cyl12
  rw [← S.ten.rect_top, ra, TensorPP.Interchange.right S.interchange,
    S.ten.rect_top, ← TensorPP.lcyl, ← S.ten.top_rect, ← ra, S.map_inv_hom, S.ten.rect_top]

variable {T : Type*} [MeasurableSpace T] {n : S.Label Y T}

/-- Tags on a tensor product label are successive tags under associativity. -/
theorem nested_wire [S.Complete] {z : Ω × T → S.pred Z} {b}
    (h : (m.tensor n (S.pair X Y)).IsTag (S.pair (X ⊗ₒ Y) Z) z b)
    (hj : (m.cyl Y).Joint (n.lcyl X)) :
    m.Nested n (S.pair Y Z) (S.pair X (Y ⊗ₒ Z)) z (S.map (tAssoc ..).hom b) :=
  h.nested (m := m) (n := n) (R := S.pair X Y) _ _ hj (S.rankIso (tAssoc ..)) (ra _)

end IsTag

end OAI.NumberTheory.Langlands.Meter
