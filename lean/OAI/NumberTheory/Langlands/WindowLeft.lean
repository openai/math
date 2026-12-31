module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Left cylinders and slides. -/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

theorem tSwapRight_braid_whisker {C : Ac} [SemTensor C] (X Y Z : C) :
    (tSwapRight X Y Z).hom ≫ₐ (tBraid X Z).hom ▷ₐ Y =
      (tBraid (X ⊗ₒ Y) Z).hom ≫ₐ (tAssoc Z X Y).inv := by
  apply (tAssoc Z X Y).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  apply (tBraid Z (X ⊗ₒ Y)).hom_isIso.cancel_right.mp
  rw [tSymmetry]
  apply (tAssoc X Y Z).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [Mor.aid_seq, tHexagon, ← Mor.seq_assoc (_ ▷ₐ Y),
    ← wr_seq, tSymmetry, tMap_aid, Mor.aid_seq, ← Mor.seq_assoc,
    tSwapRight_assoc, Mor.seq_assoc, ← wl_seq, tSymmetry, tMap_aid, Mor.seq_aid]

namespace ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : Place R)

/-- Pushing forward along a slide commutes with cylinders. -/
theorem red_cyl_slide (a b c d : ℝ) (B : R.B) {A : R.B}
    (p : (v.redPP a b).pred A) :
    (v.redTensor c d).cyl B (((v.slideAT a b c d).app A).push p) =
      ((v.slideAT a b c d).app (A ⊗ₒ B)).push ((v.redTensor a b).cyl B p) := by
  have e : (tRight (R.obj B)).Exact := R.bundleAction_exact B
  have n := tSwapRight_nat (aid (R.obj A)) (v.windowSlide a b c d) (aid (R.obj B))
  rw [tMap_aid] at n
  erw [redTensor_cyl, redTensor_cyl, e.sub_push, ← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun f => Mor.push f ((tRight (R.obj B)).sub p)) n

theorem redTensor_lcyl (a b : ℝ) (A : R.B) {B : R.B} (p : (v.redPP a b).pred B) :
    (v.redTensor a b).lcyl A p =
      (tAssoc (R.obj A) (R.obj B) (v.window a b)).inv.push ((tLeft (R.obj A)).sub p) := by
  rw [TensorPP.lcyl, redTensor_cyl]
  change ((tBraid (R.obj B) (R.obj A)).hom ▷ₐ v.window a b).push _ = _
  rw [← Mor.seq_push, tSwapRight_braid_whisker, Mor.seq_push,
    ← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]

theorem red_lcyl_slide (a b c d : ℝ) (A : R.B) {B : R.B}
    (p : (v.redPP a b).pred B) :
    (v.redTensor c d).lcyl A (((v.slideAT a b c d).app B).push p) =
      ((v.slideAT a b c d).app (A ⊗ₒ B)).push ((v.redTensor a b).lcyl A p) := by
  rw [TensorPP.lcyl, red_cyl_slide, TensorPP.lcyl]
  change ((v.red c d).map _).push _ = Mor.push _ (((v.red a b).map _).push _)
  rw [← Mor.seq_push, ← Mor.seq_push, AT.natural]

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
