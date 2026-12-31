module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.CpxMatrix
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Extreme terms

For a killed complex and faithful realization on the generators,
any composite supported on one term and closed against both
differentials is zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open DG _root_.CategoryTheory Limits Preadditive cpx

set_option autoImplicit false

variable {C : Type} [SmallCategory C] [Preadditive C] [Linear ℚ C]
  {X Y : C}

private lemma site (W : (cpx C).Obj)
    (i : W.idx) (sh : W.shift i = 0)
    (f : X ⟶ W.cell i) (g : W.cell i ⟶ Y)
    (h : ∀ j, f ≫ W.d i j = 0)
    (k : ∀ j, W.d j i ≫ g = 0) :
    ∃ (u : _ ⟶ W) (v : W ⟶ _), (ι C).map (f ≫ g) = u ≫ v := by
  let a : (cpx C).Z (single C X) W :=
    z _ _ (fun _ => col W.cell i f) {
      grade _ _ e := col_ne _ (by rintro rfl; exact e sh.symm)
      comm _ j := by
        rw [col_sum, h]
        exact (Finset.sum_eq_zero fun _ _ => zero_comp).symm
    }
  let b : (cpx C).Z W (single C Y) :=
    z _ _ (fun j _ => row W.cell i g j) {
      grade _ _ e := row_ne _ (by rintro rfl; exact e sh)
      comm j _ := by
        rw [row_sum, k]
        exact Finset.sum_eq_zero fun _ _ => comp_zero
    }
  refine ⟨(cpx C).π a,(cpx C).π b, ?_⟩
  change (tw.ι _).h.map ((lin C).π (lin.z C (f ≫ g))) = _
  rw [Strict.h_map_π, ← DGCat.π_zcomp]
  congr 1
  refine ent_ext (fun _ _ => ?_)
  change f ≫ g = ∑ j, col W.cell i f j ≫ row W.cell i g j
  rw [col_sum,row_eq]

theorem footlight {D : DGCat.{0}} [Stable D]
    (F : Enh (cpx C) D) (faith : (ι C ⋙ F.h).Faithful)
    (W : (cpx C).Obj) (z : IsZero (F.ob W))
    (i : W.idx) (f : X ⟶ W.cell i) (g : W.cell i ⟶ Y)
    (h : ∀ j, f ≫ W.d i j = 0)
    (k : ∀ j, W.d j i ≫ g = 0) :
    f ≫ g = 0 := by
  let n := -W.shift i
  let V := tw.sh W n
  have sh : V.shift i = 0 := add_neg_cancel _
  have hv : IsZero (F.h.obj V) :=
    ((tw.shift W n).stable_iff ((TriCat.stable_zero _).comap F.exact)).mpr z
  have hf (j) : f ≫ (DG.sign n • W.d i j) = 0 := by rw [Linear.comp_smul,h,smul_zero]
  have hg (j) : (DG.sign n • W.d j i) ≫ g = 0 := by rw [Linear.smul_comp,k,smul_zero]
  obtain ⟨u,v,e⟩ := site V i sh f g hf hg
  apply (ι C ⋙ F.h).map_injective
  rw [Functor.map_zero, Functor.comp_map, e, F.h.map_comp, hv.eq_of_src (F.h.map v) 0, comp_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
