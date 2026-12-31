module

public import OAI.NumberTheory.Langlands.Covers
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Covering the swap -/

public section

namespace OAI.NumberTheory.Langlands.STFun

open CategoryTheory.Langlands

open scoped Ac

variable {C D : Ac} [SemTensor C] [SemTensor D] (F : STFun C D)
variable {X Y Z : C} {x y z : D}
variable {i : Mor (F X) x} {j : Mor (F Y) y} {k : Mor (F Z) z}

lemma covers_braid (hi : i.IsIso) (hj : j.IsIso) :
    F.Covers (F.pairCmp i j) (F.pairCmp j i) (tBraid X Y).hom (tBraid x y).hom := by
  refine ⟨F.pairCmp_isIso hi hj, F.pairCmp_isIso hj hi, ?_⟩
  apply (F.mul X Y).hom_isIso.cancel_left.mp
  simp only [pairCmp, Mor.seq_assoc]
  rw [raₐ% F.braid, raₐ% IsoA.hom_inv, raₐ% IsoA.hom_inv, tBraid_nat]

lemma covers_assoc (hi : i.IsIso) (hj : j.IsIso) (hk : k.IsIso) :
    F.Covers (F.pairCmp (F.pairCmp i j) k) (F.pairCmp i (F.pairCmp j k))
      (tAssoc X Y Z).hom (tAssoc x y z).hom := by
  refine ⟨F.pairCmp_isIso (F.pairCmp_isIso hi hj) hk,
    F.pairCmp_isIso hi (F.pairCmp_isIso hj hk), ?_⟩
  apply (F.mul (X ⊗ₒ Y) Z).hom_isIso.cancel_left.mp
  have hs : ((F.mul X Y).hom ▷ₐ F Z).IsIso :=
    ((F.mul X Y).tensor (.refl _)).hom_isIso
  apply hs.cancel_left.mp
  simp only [pairCmp, Mor.seq_assoc]
  rw [raₐ% F.assoc, raₐ% IsoA.hom_inv, raₐ% IsoA.hom_inv, tMap_seq_tMap,
    raₐ% tMap_seq_tMap, Mor.aid_seq, Mor.aid_seq, raₐ% IsoA.hom_inv,
    raₐ% IsoA.hom_inv, tAssoc_nat]

lemma covers_swapRight (hi : i.IsIso) (hj : j.IsIso) (hk : k.IsIso) :
    F.Covers (F.pairCmp (F.pairCmp i j) k) (F.pairCmp (F.pairCmp i k) j)
      (tSwapRight X Y Z).hom (tSwapRight x y z).hom :=
  (F.covers_tensor (F.covers_braid hi hj) (.refl hk)).seq <|
    (F.covers_assoc hj hi hk).seq (F.covers_braid hj (F.pairCmp_isIso hi hk))

end OAI.NumberTheory.Langlands.STFun
