module

public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Operations on tensor subobjects

No exactness assumed unless specified. With `TensorRightExact`:
* `Sb.push_tensor`: compatibility with image
* `Sb.sup_tensor`, `Sb.tensor_sup`
* `Sb.tensor_eq_inf_of_monic`: rectangle via intersection of cylinders,
  if tensoring the first inclusion with the second quotient is monic.

In the biexact case: `Sb.tensor_eq_inf`, `Mor.Monic.tensor`.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

section

variable {C : Ac} [Abel C] [SemTensor C] {X X' Y Y' : C}

namespace Sb

variable (U : Sb X) (V : Sb Y)

theorem tensor_eq_push_left :
    U.tensor V = (U.incl ▷ₐ Y).push ((tLeft U.obj).sub V) := by
  rw [tensor, ← wl_seq_wr, Mor.range_seq]
  rfl

theorem tensor_eq_push_right :
    U.tensor V = (X ◁ₐ V.incl).push ((tRight V.obj).sub U) := by
  rw [tensor, ← wr_seq_wl, Mor.range_seq]
  rfl

theorem tensor_top (Y : C) : U.tensor (⊤ : Sb Y) = (tRight Y).sub U := by
  rw [tensor_eq_push_left, AF.sub_top, Mor.push_top]
  rfl

theorem top_tensor (X : C) (V : Sb Y) : (⊤ : Sb X).tensor V = (tLeft X).sub V := by
  rw [tensor_eq_push_right, AF.sub_top, Mor.push_top]
  rfl

@[simp] theorem top_tensor_top (X Y : C) :
    (⊤ : Sb X).tensor (⊤ : Sb Y) = ⊤ :=
  (top_tensor ..).trans (AF.sub_top _)

@[simp] theorem tensor_bot (Y : C) : U.tensor (⊥ : Sb Y) = ⊥ := by
  rw [tensor_eq_push_left, AF.sub_bot, Mor.push_bot]

@[simp] theorem bot_tensor (X : C) (V : Sb Y) : (⊥ : Sb X).tensor V = ⊥ := by
  rw [tensor_eq_push_right, AF.sub_bot, Mor.push_bot]

theorem tensor_mono {U U' : Sb X} {V V' : Sb Y} (hu : U ≤ U') (hv : V ≤ V') :
    U.tensor V ≤ U'.tensor V' := by
  apply le_trans (b := U'.tensor V)
  · rw [tensor_eq_push_right, tensor_eq_push_right]
    exact Mor.push_mono _ (AF.sub_mono _ hu)
  · rw [tensor_eq_push_left, tensor_eq_push_left]
    exact Mor.push_mono _ (AF.sub_mono _ hv)

theorem push_tensor_eq_range (f : Mor X X') (g : Mor Y Y') :
    (f ⊗ₐ g).push (U.tensor V) = ((U.incl ≫ₐ f) ⊗ₐ (V.incl ≫ₐ g)).range := by
  rw [tensor, ← Mor.range_seq, tMap_seq_tMap]

theorem braid_push_tensor : (tBraid X Y).hom.push (U.tensor V) = V.tensor U := by
  rw [tensor, ← Mor.range_seq, tBraid_nat, (tBraid ..).hom_epic.range_seq]
  rfl

variable [TensorRightExact C]

theorem sup_tensor (U U' : Sb X) (V : Sb Y) :
    (U ⊔ U').tensor V = U.tensor V ⊔ U'.tensor V := by
  rw [tensor_eq_push_right, tensor_eq_push_right, tensor_eq_push_right,
    (tRight_rightExact _).sub_sup, Mor.push_sup]

theorem tensor_sup (V V' : Sb Y) :
    U.tensor (V ⊔ V') = U.tensor V ⊔ U.tensor V' := by
  rw [tensor_eq_push_left, tensor_eq_push_left, tensor_eq_push_left,
    (tLeft_rightExact _).sub_sup, Mor.push_sup]

end Sb

theorem Mor.Epic.tensor [TensorRightExact C] {f : Mor X X'} {g : Mor Y Y'}
    (hf : f.Epic) (hg : g.Epic) : (f ⊗ₐ g).Epic := by
  rw [← wl_seq_wr]
  exact ((tLeft_rightExact X).map_epic hg).seq ((tRight_rightExact Y').map_epic hf)

theorem Mor.Monic.tensor [TensorExact C] {f : Mor X X'} {g : Mor Y Y'}
    (hf : f.Monic) (hg : g.Monic) : (f ⊗ₐ g).Monic := by
  rw [← wl_seq_wr]
  exact ((tLeft_exact X).map_monic hg).seq ((tRight_exact Y').map_monic hf)

section

variable [TensorRightExact C]

theorem Mor.range_tensor (f : Mor X X') (g : Mor Y Y') :
    (f ⊗ₐ g).range = f.range.tensor g.range := by
  rw [Sb.tensor, ← (f.factor_epic.tensor g.factor_epic).range_seq, tMap_seq_tMap,
    Mor.factor_incl, Mor.factor_incl]

theorem Sb.push_tensor (f : Mor X X') (g : Mor Y Y') (U : Sb X) (V : Sb Y) :
    (f ⊗ₐ g).push (U.tensor V) = (f.push U).tensor (g.push V) := by
  rw [push_tensor_eq_range, Mor.range_tensor, Mor.range_seq, range_incl,
    Mor.range_seq, range_incl]

theorem Sb.assoc_push_tensor (U : Sb X) (V : Sb Y) {Z : C} (W : Sb Z) :
    (tAssoc X Y Z).hom.push ((U.tensor V).tensor W) =
      U.tensor (V.tensor W) := by
  rw [← U.range_incl, ← V.range_incl, ← W.range_incl]
  simp only [← Mor.range_tensor]
  rw [← Mor.range_seq, tAssoc_nat, (tAssoc ..).hom_epic.range_seq]

/-- Intersection of cylinders, under a local flatness condition. -/
theorem Sb.tensor_eq_inf_of_monic (U : Sb X) (V : Sb Y) (h : (U.incl ▷ₐ V.quot).Monic) :
    U.tensor V = (tRight Y).sub U ⊓ (tLeft X).sub V := by
  have hv (Z : C) : (tLeft Z).sub V = (Z ◁ₐ V.proj).ker :=
    (tLeft_rightExact Z).sub_eq_ker_proj V
  have hp : (U.incl ▷ₐ Y).pull ((tLeft X).sub V) = (tLeft U.obj).sub V := by
    rw [hv, hv, ← Mor.ker_seq, wr_seq_wl, ← wl_seq_wr, h.ker_seq]
  rw [tensor_eq_push_left, ← hp, Mor.push_pull, inf_comm]
  rfl

end

theorem Sb.tensor_eq_inf [TensorExact C] (U : Sb X) (V : Sb Y) :
    U.tensor V = (tRight Y).sub U ⊓ (tLeft X).sub V :=
  U.tensor_eq_inf_of_monic V ((tRight_exact _).map_monic U.incl_monic)

theorem STFun.sub_tensor {D : Ac} [Abel D] [SemTensor D] [TensorRightExact D]
    (F : STFun C D) (h : F.toAF.RightExact) (U : Sb X) (V : Sb Y) :
    F.sub (U.tensor V) = (F.mul X Y).hom.push ((F.sub U).tensor (F.sub V)) := by
  rw [Sb.tensor, h.sub_range, ← (F.mul U.obj V.obj).hom_epic.range_seq,
    ← F.mul_nat, Mor.range_seq, Mor.range_tensor]
  rfl

end

variable {C : Ac} [Abel C] [Tensor C] {X : C}

theorem Sb.lunit_push_tensor (U : Sb X) :
    (tLUnit X).hom.push ((⊤ : Sb (tUnit C)).tensor U) = U := by
  rw [Sb.top_tensor, AF.sub, ← Mor.range_seq]
  change (tUnit C ◁ₐ U.incl ≫ₐ (tLUnit X).hom).range = _
  rw [tLUnit_nat, (tLUnit _).hom_epic.range_seq, U.range_incl]

theorem Sb.runit_push_tensor (U : Sb X) :
    (tRUnit X).hom.push (U.tensor (⊤ : Sb (tUnit C))) = U := by
  rw [Sb.tensor_top, AF.sub, ← Mor.range_seq]
  change (U.incl ▷ₐ tUnit C ≫ₐ (tRUnit X).hom).range = _
  rw [tRUnit_nat, (tRUnit _).hom_epic.range_seq, U.range_incl]

end OAI.NumberTheory.Langlands
