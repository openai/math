module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Pattern
public import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Naturality of the broad arc lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

private theorem perm {C : Ac} [SemTensor C] (X Y W : C) :
    (tBraid (Y ⊗ₒ W) X).hom ≫ₐ (tAssoc X Y W).inv ≫ₐ (tBraid (X ⊗ₒ Y) W).hom =
      (tBraid Y W).hom ▷ₐ X ≫ₐ (tAssoc W Y X).hom ≫ₐ W ◁ₐ (tBraid Y X).hom := by
  apply (tBraid W (X ⊗ₒ Y)).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, tSymmetry, Mor.seq_aid]
  rw [tBraid_nat]
  have h : (tBraid (Y ⊗ₒ W) X).hom ≫ₐ (tAssoc X Y W).inv =
      (tSwapRight Y W X).hom ≫ₐ (tBraid Y X).hom ▷ₐ W := by
    apply (tSwapRight Y X W).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc _ (tSwapRight ..).hom, tSwapRight_invol, Mor.aid_seq, tSwapRight_hom,
      Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (tBraid ..).hom, tSymmetry, Mor.aid_seq,
      IsoA.hom_inv, Mor.seq_aid]
  rw [h, tSwapRight_hom]
  simp only [Mor.seq_assoc]

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable {p : Profile T.K} {w : NNReal} {Y : B.R.N}

theorem image_inc (h : p.mass ≤ w) (f : Mor X Y)
    {x : (duo T).pred X} {y : (duo T).pred Y} (he : (duo T).map f x ≤ y) :
    (duo T).map (A.tapeWire w ◁ₐ f) (r.image w p x) ≤ r.image w p y := by
  rw [image, image, ← (duo T).map_seq, ← tBraid_nat, (duo T).map_seq]
  exact (duo T).map_mono _ ((r.ready h).wCut_inc f he)

theorem image_iso (h : p.mass ≤ w) (e : IsoA X Y) (x : (duo T).pred X) :
    r.image w p ((duo T).map e.hom x) =
      (duo T).map (A.tapeWire w ◁ₐ e.hom) (r.image w p x) := by
  apply le_antisymm _ (r.image_inc h e.hom le_rfl)
  change _ ≤ (duo T).map ((tLeft (A.tapeWire w)).iso e).hom _
  rw [(duo T).map_hom ((tLeft (A.tapeWire w)).iso e), ← (duo T).map_le_iff]
  exact r.image_inc h e.inv ((duo T).map_inv_hom ..).le

omit [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private theorem lcyl_as (X : B.R.N) (y : (duo T).pred Y) :
    (duo T).ten.lcyl X y = (duo T).map (tBraid Y X).hom ((duo T).ten.cyl X y) := by
  rw [← (duo T).ten.braid_lcyl, ← (duo T).map_seq, tSymmetry, (duo T).map_aid]

theorem image_lcyl (h : p.mass ≤ w) (X : B.R.N) (y : (duo T).pred Y) :
    r.image w p ((duo T).ten.lcyl X y) = (duo T).ten.cyl13 X (r.image w p y) := by
  have e := congrArg ((duo T).map (tAssoc X Y _).inv) ((r.ready h).wCut_lcyl X y)
  rw [(duo T).map_inv_hom, lcyl_as X (r.arc.wCut w p y)] at e
  rw [image, image, TensorPP.cyl13, TensorPP.cyl12, (duo T).ten.cyl_map, e]
  simp only [← (duo T).map_seq, Mor.seq_assoc, perm]

theorem image_cyl (h : p.mass ≤ w) (x : (duo T).pred X) (Y : B.R.N) :
    r.image w p ((duo T).ten.cyl Y x) = (duo T).ten.cyl12 Y (r.image w p x) := by
  rw [← (duo T).ten.braid_lcyl, r.image_iso h, r.image_lcyl h, TensorPP.cyl13,
    ← (duo T).map_seq, ← wl_seq, tSymmetry, tMap_aid, (duo T).map_aid]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
