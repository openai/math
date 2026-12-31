module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wheel.Wax
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip

/-! Wheel pieces serving insertion hinges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wheel

open CategoryTheory.Langlands

open PointJob
open scoped Ac

section

variable {N : Ac.{0}} [Tensor N] {a x w b r v : N}

/-- Active tensored with a projection of passive. -/
def Parallel (m : IsoA (a ⊗ₒ x) w) (j : IsoA (a ⊗ₒ r) v)
    (g : Mor (x ⊗ₒ b) r) (f : Mor (w ⊗ₒ b) v) : Prop :=
  m.hom ▷ₐ b ≫ₐ f = (tAssoc ..).hom ≫ₐ a ◁ₐ g ≫ₐ j.hom

end

section
variable {C : Ac.{0}} [Abel C] [SemTensor C] [TensorRightExact C] {a x w b r v : C}

private lemma stitch (M : Mor (a ⊗ₒ x) w) (J : Mor (a ⊗ₒ r) v)
    (G : Mor (x ⊗ₒ b) r) (F : Mor (w ⊗ₒ b) v)
    (h : M ▷ₐ b ≫ₐ F = (tAssoc ..).hom ≫ₐ a ◁ₐ G ≫ₐ J)
    (S : Sb a) (T : Sb x) :
    F.push ((M.push (S.tensor T)).tensor ⊤) = J.push (S.tensor (G.push (T.tensor ⊤))) := by
  rw [← Mor.aid_push (⊤ : Sb b), ← Sb.push_tensor, ← Mor.seq_push, h, Mor.seq_push,
    Sb.assoc_push_tensor, Mor.seq_push,Sb.push_tensor,Mor.aid_push,Mor.aid_push]

end

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {A X W B R V : FB C} {d c : ℝ}

def seam (m : IsoA (A ⊗ₒ X) W) (S : Sb (win d A)) (T : Sb (win d X)) : Sb (win d W) :=
  ((win d).map m.hom).push (S.tensor T)

variable {m : IsoA (A ⊗ₒ X) W} {j : IsoA (A ⊗ₒ R) V}
  {g : Mor (X ⊗ₒ B) R} {f : Mor (W ⊗ₒ B) V}

variable [Subsingleton (Eval C)]

lemma stitch_turn (h : Parallel m j g f) (S : Sb (win d A)) (T : Sb (win d X)) :
    turn f d (seam m S T) = seam j S (turn g d T) :=
  stitch ((win d).map m.hom) ((win d).map j.hom) ((win d).map g) ((win d).map f)
    (congrArg (win d).map h) S T

lemma stitch_mirror (h : Parallel m j g f) (S : Sb (win d A)) (T : Sb (win d X)) :
    turn f d (seam m S T) ≤ mirror j d S := by
  rw [stitch_turn h]
  exact Mor.push_mono _ (Sb.tensor_mono le_rfl le_top)

variable [GenericKit.{0}] [LengthComplete C]
open Rates

omit [Subsingleton (Eval C)] in
lemma red_stitched (x : Sb (gen C A)) (y : Sb (gen C X)) :
    genRed d (stitched m x y) = seam m (genRed d x) (genRed d y) := by
  change genRed d (((gen C).map m.hom).push _) = _
  rw [genRed_push m.hom_isIso.strictMono, genRed_tensor, seam]

lemma push (p : Pays B c) (h : Parallel m j g f)
    (x : Sb (gen C A)) (y : Sb (gen C X)) (Z : Sb (win d A)) :
    c * gap (turn f d (genRed d (stitched m x y))) (mirror j d Z) ≤
      gap (genRed d x) Z * rk y := by
  rw [red_stitched]
  apply (mul_le_mul_of_nonneg_left
    (gap_anti_right (stitch_mirror h Z (genRed d y)) _) p.pos.le).trans
  apply (loss f p ..).trans
  apply (Mor.gap_push ..).trans
  exact (gap_tensor _ _ _ (killed_win ..)).trans
    (mul_le_mul_of_nonneg_left (thick_genRed ..) (gap_nonneg ..))

omit [Subsingleton (Eval C)] in
lemma bid_stitched [DecidableEq (Sb (gen C W))] (x : Sb (gen C A))
    (s : Finset (Sb (gen C X))) :
    bid d (s.image (stitched m x)) = seam m (genRed d x) (bid d s) := by
  classical
  simp only [bid,Finset.sup_image,Function.comp_def,red_stitched,seam]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty,Sb.tensor_bot,Mor.push_bot]
  | @insert y s _ ih => rw [Finset.sup_insert, Finset.sup_insert,
      Sb.tensor_sup,Mor.push_sup,ih]

lemma seam_right (m : IsoA (A ⊗ₒ X) W) (x : Sb (gen C A)) (T U : Sb (win d X)) :
    gap (seam m (genRed d x) T) (seam m (genRed d x) U) ≤ gap T U * rk x := by
  apply (Mor.gap_push ..).trans
  rw [← Sb.braid_push_tensor T,← Sb.braid_push_tensor U]
  apply (Mor.gap_push ..).trans
  exact (gap_tensor _ _ _ (killed_win ..)).trans
    (mul_le_mul_of_nonneg_left (thick_genRed ..) (gap_nonneg ..))

lemma serves (p : Pays B c) (h : Parallel m j g f) (wr : width R = 1)
    (proj : Transverse.Projects width g c 0) :
    (piece f j p).Serves m c where
  shines := shines j wr
  small := small f p
  red _ := turn_genRed f
  loss _ := loss f p
  cost _ _ := rfl
  push _ := push p h
  rich {δ} pos _ x s rich {d} hd := by
    classical
    change gap (genRed d (ray j.hom x)) (turn f d _) ≤ _
    rw [bid_stitched (m := m),genRed_ray,stitch_turn h]
    apply (seam_right j x ⊤ _).trans
    rw [mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right (rich_fill proj p wr pos s rich hd) (rk_nonneg x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wheel
