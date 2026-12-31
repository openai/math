module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
import OAI.NumberTheory.Langlands.Sb.SbTensorLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Coefficient operations on generic cuts
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open CategoryTheory.Langlands

open ArithmeticIntersections OrderDual
open scoped Ac

section

variable {G : Ac} [Abel G] [Measured G] {X Y : G}

lemma rk_dual (x : Sb X) : rk (toDual x) = len G X - rk x := by
  rw [rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, zero_add, Sb.rk_top]

lemma rk_emit_bot (X : G) : rk (⊥ : (Sb X)ᵒᵈ) = 0 := by
  rw [← toDual_top, rk_dual, Sb.rk_top, sub_self]

lemma rk_emit_top (X : G) : rk (⊤ : (Sb X)ᵒᵈ) = len G X := by
  rw [← toDual_bot, rk_dual, Sb.rk_bot, sub_zero]

lemma rk_dual_iso (i : IsoA X Y) (x : Sb X) :
    rk (toDual (i.hom.push x)) = rk (toDual x) := by
  rw [rk_dual, rk_dual, (len G).iso i]
  exact congrArg _ ((len G).sb_push_monic i.hom_monic x)

variable [Tensor G] [TensorMeasured G]

private lemma sb_rk_tensor (x : Sb X) (y : Sb Y) :
    rk (x.tensor y) = rk x * rk y :=
  x.len_sb_tensor y

lemma rk_dual_right (x : Sb X) (Y : G) :
    rk (toDual ((tRight Y).sub x)) = rk (toDual x) * len G Y := by
  erw [rk_dual, len_tObj X Y, rk_dual, ← Sb.tensor_top, sb_rk_tensor, Sb.rk_top, sub_mul]

lemma rk_dual_left (X : G) (y : Sb Y) :
    rk (toDual ((tLeft X).sub y)) = len G X * rk (toDual y) := by
  erw [rk_dual, len_tObj X Y, rk_dual, ← Sb.top_tensor, sb_rk_tensor, Sb.rk_top, mul_sub]

lemma rk_dual_box (x : Sb X) (y : Sb Y) :
    rk (toDual ((tRight Y).sub x ⊔ (tLeft X).sub y)) =
      rk (toDual x) * rk (toDual y) := by
  erw [rk_dual, len_tObj X Y, rk_dual, rk_dual]
  have h := rk_sup_add_rk_inf ((tRight Y).sub x) ((tLeft X).sub y)
  rw [← x.tensor_eq_inf y, ← x.tensor_top, ← Sb.top_tensor, sb_rk_tensor,
    sb_rk_tensor, sb_rk_tensor, Sb.rk_top, Sb.rk_top, x.tensor_top, Sb.top_tensor] at h
  linarith only [h]

end

variable {R : Arith} {K : Sky} (S : Seat R K) (C D N : R.Bundle)
variable (i : IsoA C.gen D.gen) (w : ℝ) (x y : S.Ecut C w)

lemma cylCut_bot : S.cylCut C N w ⊥ = ⊥ := by
  rw [cylCut, ofDual_bot, AF.sub_top, Mor.push_top, (tAssoc ..).hom_epic.range]
  rfl

lemma cylCut_top : S.cylCut C N w ⊤ = ⊤ := by
  rw [cylCut, ofDual_top, AF.sub_bot, Mor.push_bot]
  rfl

lemma cylCut_sup :
    S.cylCut C N w (x ⊔ y) = S.cylCut C N w x ⊔ S.cylCut C N w y := by
  rw [cylCut, ofDual_sup, (tRight_exact _).sub_inf, (tAssoc ..).hom_monic.push_inf]
  rfl

lemma cylCut_inf :
    S.cylCut C N w (x ⊓ y) = S.cylCut C N w x ⊓ S.cylCut C N w y := by
  rw [cylCut, ofDual_inf, (tRight_exact _).sub_sup, Mor.push_sup]
  rfl

lemma rk_cylCut : rk (S.cylCut C N w x) = rk x * N.rank :=
  (rk_dual_iso (tAssoc (S.t.T w).gen C.gen N.gen) _).trans (rk_dual_right x.ofDual N.gen)

lemma cylCut_slot (F) :
    S.cylCut C N w (S.slot C w F) = S.slot (C.tensor N) w F := by
  rw [cylCut, slot, ofDual_toDual, ← Sb.tensor_top, ← Sb.tensor_top, Sb.assoc_push_tensor,
    Sb.top_tensor_top, Sb.tensor_top]
  rfl

lemma cylCut_st (z : C.Cutᵒᵈ) :
    S.cylCut C N w (S.st C w z) =
      S.st (C.tensor N) w (toDual ((tRight N.gen).sub z.ofDual)) := by
  rw [cylCut, st, ofDual_toDual, ← Sb.tensor_top, ← Sb.top_tensor, Sb.assoc_push_tensor,
    Sb.top_tensor, Sb.tensor_top]
  rfl

private def ti := (IsoA.refl (S.t.T w).gen).tensor i

private lemma isoCut_eq : S.isoCut C D i w x = toDual ((ti S C D i w).hom.push x.ofDual) := rfl

lemma isoCut_bot : S.isoCut C D i w ⊥ = ⊥ := by
  rw [isoCut_eq, ofDual_bot, Mor.push_top, (ti ..).hom_epic.range]
  rfl

lemma isoCut_top : S.isoCut C D i w ⊤ = ⊤ := by
  rw [isoCut_eq, ofDual_top, Mor.push_bot]
  rfl

lemma isoCut_sup :
    S.isoCut C D i w (x ⊔ y) = S.isoCut C D i w x ⊔ S.isoCut C D i w y := by
  rw [isoCut_eq, ofDual_sup, (ti ..).hom_monic.push_inf]
  rfl

lemma isoCut_inf :
    S.isoCut C D i w (x ⊓ y) = S.isoCut C D i w x ⊓ S.isoCut C D i w y := by
  rw [isoCut_eq, ofDual_inf, Mor.push_sup]
  rfl

lemma rk_isoCut : rk (S.isoCut C D i w x) = rk x :=
  rk_dual_iso (ti S C D i w) x.ofDual

lemma isoCut_slot (F) :
    S.isoCut C D i w (S.slot C w F) = S.slot D w F := by
  rw [isoCut, slot, ofDual_toDual, ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push,
    Mor.push_top, i.hom_epic.range, Sb.tensor_top]
  rfl

lemma isoCut_st (z : C.Cutᵒᵈ) :
    S.isoCut C D i w (S.st C w z) = S.st D w (toDual (i.hom.push z.ofDual)) := by
  rw [isoCut, st, ofDual_toDual, ← Sb.top_tensor, Sb.push_tensor, Mor.aid_push,
    Sb.top_tensor]
  rfl

lemma transport {A : Ac} [Abel A] {X Y Z W : A} (j : IsoA X Z) (k : IsoA Y W)
    (f : Mor X Y) (g : Mor Z W) (e : f ≫ₐ k.hom = j.hom ≫ₐ g) (x : Sb Y) :
    g.pull (k.hom.push x) = j.hom.push (f.pull x) := by
  apply j.hom_epic.pull_injective
  rw [← Mor.seq_pull, ← e, Mor.seq_pull, k.hom_monic.pull_push, j.hom_monic.pull_push]

lemma rad_isoCut (q v) :
    S.rad D q v w (S.isoCut C D i w x) = S.isoCut C D i v (S.rad C q v w x) :=
  congrArg toDual (transport (ti S C D i v) (ti S C D i w)
    (S.radixG C q v w) (S.radixG D q v w)
    ((wr_seq_wl (S.t.radTG q v w) i.hom).trans (wl_seq_wr _ _).symm) x.ofDual)

lemma rad_cylCut (q v) :
    S.rad (C.tensor N) q v w (S.cylCut C N w x) =
      S.cylCut C N v (S.rad C q v w x) := by
  unfold rad cylCut
  rw [ofDual_toDual, ofDual_toDual, (tRight_exact _).sub_pull]
  have e := tAssoc_nat (S.t.radTG q v w) (aid C.gen) (aid N.gen)
  rw [tMap_aid] at e
  exact congrArg toDual (transport _ _ _ _ e _)

lemma rk_slot_kernel (F) :
    rk (S.slot C w F) = rk (toDual (S.l.kernel w F)) * C.rank :=
  rk_dual_right (S.l.kernel w F) C.gen

lemma rad_st_le (q v) (z : C.Cutᵒᵈ) :
    S.rad C q v w (S.st C w z) ≤ S.st C v z := by
  change (tLeft _).sub z.ofDual ≤
    (S.t.radTG q v w ▷ₐ C.gen).pull ((tLeft _).sub z.ofDual)
  rw [← Mor.push_le_iff, ← Sb.top_tensor, ← Sb.top_tensor, Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_top le_rfl

namespace Generic

variable {S w} (g : S.Generic)
include g

lemma kernel_codim (hw : 0 ≤ w) (F) :
    rk (toDual (S.l.kernel w F)) = min F.mass w := by
  have r : R.unit.rank = 1 := R.rank_unit
  simpa only [S.rk_slot_kernel, r, mul_one] using g.rk_slot R.unit hw F

lemma rank_draw (hw : 0 ≤ w) (F z) :
    rk (S.draw C F z w) = min F.mass w * rk z := by
  rw [← g.kernel_codim hw]
  exact rk_dual_box (S.l.kernel w F) z.ofDual

lemma draw_inf_slot (hw : 0 ≤ w) {F G : Profile K.G}
    (h : G.toFun ≤ᵐ[K.κ] F) (z) :
    S.draw C F z w ⊓ S.slot C w G = S.draw C G z w := by
  rw [draw, inf_right_comm, inf_eq_right.mpr (g.slot_mono C hw h)]
  rfl

end Generic

lemma cylCut_mono : Monotone (S.cylCut C N w) := by
  intro x y h
  rw [← sup_eq_right, ← cylCut_sup, sup_eq_right.mpr h]

lemma isoCut_mono : Monotone (S.isoCut C D i w) := by
  intro x y h
  rw [← sup_eq_right, ← isoCut_sup, sup_eq_right.mpr h]

lemma isoCut_refl :
    S.isoCut C C (IsoA.refl _) w x = x := by
  rw [isoCut, IsoA.refl_hom, tMap_aid, Mor.aid_push]
  rfl

lemma isoCut_trans (j : IsoA D.gen N.gen) :
    S.isoCut C N (i.trans j) w x = S.isoCut D N j w (S.isoCut C D i w x) := by
  rw [isoCut, IsoA.trans_hom, wl_seq, Mor.seq_push]
  rfl

lemma isoCut_symm :
    S.isoCut D C i.symm w (S.isoCut C D i w x) = x := by
  rw [← isoCut_trans, i.self_trans_symm, isoCut_refl]

lemma isoCut_le_isoCut :
    S.isoCut C D i w x ≤ S.isoCut C D i w y ↔ x ≤ y :=
  ⟨fun h => by simpa only [isoCut_symm] using S.isoCut_mono _ _ i.symm _ h,
   fun h => S.isoCut_mono _ _ _ _ h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
