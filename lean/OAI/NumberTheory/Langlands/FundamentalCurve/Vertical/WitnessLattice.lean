module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Lattice paths of patterns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Tint

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {e : T.Active y} (d : e.Diagonal) (p q : Pattern T y)

def addIso : e.R.UnitForm ≃o e.R.UnitForm where
  toFun z := z + witnessLine d p
  invFun z := z + witnessLine d (-p)
  left_inv z := by
    dsimp
    rw [add_assoc, ← witnessLine_add, add_neg_cancel, witnessLine_zero, add_zero]
  right_inv z := by
    dsimp
    rw [add_assoc, ← witnessLine_add, neg_add_cancel, witnessLine_zero, add_zero]
  map_rel_iff' := by
    intro z w
    change z + witnessLine d p ≤ w + witnessLine d p ↔ _
    refine ⟨fun h => ?_, fun h => add_le_add h le_rfl⟩
    have k := add_le_add h (le_refl (witnessLine d (-p)))
    rwa [add_assoc, add_assoc, ← witnessLine_add, add_neg_cancel, witnessLine_zero,
      add_zero, add_zero] at k

theorem addIso_witness : addIso d p (witnessLine d q) = witnessLine d (q+p) :=
  (witnessLine_add ..).symm


variable [d.Good]

attribute [local instance] sideFin

theorem apart_pigment (f g : Paint T y) (h : ∀ i, f i ⊓ g i = 0) :
    Apart (pigment d f) (pigment d g) := by
  refine Apart.sum_right (pigment_le d f) _ _ (fun i _ => Apart.symm ?_)
  let l := d.lines i.1 i.2
  refine Apart.sum_right (l.negative_le _) _ _ (fun j _ => ?_)
  by_cases he : i = j
  · subst j
    have hu := l.negative_inf (f i) (g i)
    rw [h, Lines.negative_zero] at hu
    exact Apart.symm hu
  exact apart_cross d he _ _

private theorem apart_shift :
    Apart (witnessLine d (p - (p ⊔ q))) (witnessLine d (q - (p ⊔ q))) := by
  rw [witnessLine_nonpos d (sub_nonpos.mpr le_sup_left),
    witnessLine_nonpos d (sub_nonpos.mpr le_sup_right)]
  apply apart_pigment
  intro i
  ext a
  change (p - (p ⊔ q)).loss i a ⊓ (q - (p ⊔ q)).loss i a = 0
  simp only [Pattern.loss_apply, Pattern.sub_val, Pattern.sup_val]
  rcases le_total (p.val i a) (q.val i a) with h|h
  · rw [sup_eq_right.mpr h, sub_self, neg_zero, sup_idem, inf_eq_right.mpr le_sup_right]
  · rw [sup_eq_left.mpr h, sub_self, neg_zero, sup_idem, inf_eq_left.mpr le_sup_right]

theorem lub_witness :
    IsLUB {witnessLine d p, witnessLine d q} (witnessLine d (p ⊔ q)) := by
  let t := p ⊔ q
  let f := addIso d t
  have h : IsLUB (f '' {witnessLine d (p-t), witnessLine d (q-t)}) (f (witnessLine d 0)) := by
    rw [f.isLUB_image, OrderIso.symm_apply_apply, witnessLine_zero]
    exact apart_shift ..
  simpa only [Set.image_insert_eq, Set.image_singleton, f,
    addIso_witness, sub_add_cancel,zero_add] using h

theorem glb_witness :
    IsGLB {witnessLine d p, witnessLine d q} (witnessLine d (p ⊓ q)) := by
  let t := p ⊔ q
  let f := addIso d t
  have h : IsGLB (f '' {witnessLine d (p-t), witnessLine d (q-t)})
      (f (witnessLine d (p ⊓ q - t))) := by
    have he : p ⊓ q - t = (p-t)+(q-t) := by
      have : p ⊓ q = p+q-t := eq_sub_of_add_eq (inf_add_sup ..)
      rw [this]; abel
    rw [f.isGLB_image, OrderIso.symm_apply_apply, he, witnessLine_add]
    exact (apart_shift ..).lower
  simpa only [Set.image_insert_eq, Set.image_singleton, f, addIso_witness,
    sub_add_cancel] using h

theorem le_witness_iff : witnessLine d p ≤ witnessLine d q ↔ p.AELe q := by
  have h := lub_witness d p q
  have hp : witnessLine d p ≤ witnessLine d (p ⊔ q) := h.1 (by simp)
  have hq : witnessLine d q ≤ witnessLine d (p ⊔ q) := h.1 (by simp)
  rw [← Pattern.weight_sup_iff, ← deg_witnessLine d, ← deg_witnessLine d]
  constructor
  · intro le
    have hu : witnessLine d (p ⊔ q) ≤ witnessLine d q := h.2 (by
      rintro _ (rfl|rfl)
      · exact le
      · exact le_rfl)
    exact congrArg Form.deg (hu.antisymm hq)
  · intro e
    rcases hq.eq_or_lt with k|k
    · exact hp.trans_eq k.symm
    exact False.elim ((Form.deg_lt_of_lt k).ne e.symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
