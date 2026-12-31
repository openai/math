module

public import OAI.NumberTheory.Langlands.NFlag.Balanced
public import OAI.NumberTheory.Langlands.ArrayHead
public import OAI.NumberTheory.Langlands.Law.Swap.Proto
public import OAI.NumberTheory.Langlands.Port.Repeat
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # Rolling up balanced flags into flat cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open Port
open Law.Swap

variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {X Y D : A} {n : ℕ}
local notation "ν" => Length.sb (len A)

variable {I : Type} [Fintype I]

theorem Port.rep_cut (I : Type) [Finite I] (U : Sb X) :
    (rep I X).sub U = Sb.prodPi (fun _ => U) := by
  rw [rep, sub_trans, sub_ofIso, sub_inr, AF.sub, ← Mor.range_seq]
  change (_ ◁ₐ U.incl ≫ₐ _).range = _
  rw [copies.unfoldReg_nat _ U.incl, (copies.unfoldReg _ _).hom_epic.range_seq, bipro.range_map]
  simp


omit [Fintype I] in
theorem rep_load (I : Type) [Finite I] (p : Port D X) (K : A) (V : Sb (D ⊗ₒ K)) :
    ((tRight K).biproIso _).hom.push ((((p.trans (rep I X)).tensor (refl K))).sub V) =
      Sb.prodPi (fun _ => (p.tensor (refl K)).sub V) := by
  rw [← sub_ofIso, ← sub_trans]
  conv_lhs => rw [← trans_refl (refl K), ← tensor_trans_tensor, trans_assoc, rep_tensor]
  rw [sub_trans, Port.rep_cut]

namespace NFlag

open CategoryTheory.Langlands

variable (F : NFlag n (Sb X))

omit [Tensor A] [TensorMeasured A] in
theorem slice_along_iso (e : IsoA X Y) (U : Sb X) :
    (F.along e).slice (e.hom.push U) = F.slice U := by
  simp only [slice, ge_along, ← e.hom_monic.push_inf, mass_sb, (len A).sb_push_monic e.hom_monic]

omit [Tensor A] [TensorMeasured A] in
theorem tr_along_iso (e : IsoA X Y) :
    (F.along e).tr = F.tr := by
  simp only [tr, ge_along, mass_sb, (len A).sb_push_monic e.hom_monic]

omit [Tensor A] [TensorMeasured A] in
theorem slice_direct_prod (F : I → NFlag n (Sb X)) (U : I → Sb X) :
    (direct F).slice (Sb.prodPi U) = ∑ i, (F i).slice (U i) := by
  simp only [slice, ge_direct, ← Sb.prodPi_inf, mass_sb, Length.sb_prodPi]
  exact Finset.sum_comm

omit [Tensor A] [TensorMeasured A] in
theorem tr_direct_rows (F : I → NFlag n (Sb X)) :
    (direct F).tr = ∑ i, (F i).tr := by
  simpa using slice_direct_prod F (fun _ => ⊤)

variable {F} {r : ℝ} {p : Port D X}

theorem Balanced.along (h : F.Balanced p r) (e : IsoA X Y) :
    (F.along e).Balanced (p.trans (ofIso e)) r := by
  intro K k V
  have eq : (p.trans (ofIso e)).tensor (refl K) =
      (p.tensor (refl K)).trans (ofIso ((tRight K).iso e)) := by
    rw [show (tRight K).iso e = e.tensor (.refl K) from rfl, ofIso_tensor,
      tensor_trans_tensor, ofIso_refl, trans_refl]
  erw [eq, sub_trans, sub_ofIso, along_transport, tr_along_iso,
      slice_along_iso, ← (len A).iso ((tRight K).iso e)]
  exact h K k V

theorem balanced_assemble {G : NFlag n (Sb (copies I X))} (o : LinearOrder I)
    (h : ∀ i, (G.head o i).Balanced p r) :
    G.Balanced (p.trans (rep I X)) r := by
  intro K k V
  let e := (tRight K).biproIso (fun _ : I => X)
  rw [← slice_along_iso _ e, ← tr_along_iso _ e, rep_load]
  refine le_trans ((G.array (tRight K)).le_slice_grade o _) ?_
  erw [← (G.array (tRight K)).tr_grade o, Sb.grade_prodPi, grade,
    slice_direct_prod, tr_direct_rows, (len A).iso e, Length.apply_bipro,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [head_array _ (tRight_exact K)]
  exact h i K k V

variable (F)

def roll : Sb (copies (Fin n) X) :=
  Sb.prodPi (fun i => F.ge (i.val + 1))

omit [Tensor A] [TensorMeasured A] in
theorem sb_roll (U : Sb X) :
    ν (F.roll ⊓ Sb.prodPi (fun _ => U)) = F.slice U := by
  simp only [roll, ← Sb.prodPi_inf, Length.sb_prodPi, slice, mass_sb]
  rw [← Fin.sum_univ_eq_sum_range]


omit [Tensor A] [TensorMeasured A] in
theorem sb_roll_top : ν F.roll = F.tr := by simpa using F.sb_roll ⊤

variable {F}

theorem Balanced.flat (h : F.Balanced p r) :
    Flat (p.trans (rep (Fin n) X)) F.roll (r * len A X) := by
  intro K k V
  let e := (tRight K).biproIso (fun _ : Fin n => X)
  have m : e.hom.push ((inl _ K).sub F.roll) =
      (F.transport (tRight K)).roll := by
    rw [sub_inl, roll, AF.sub_prodPi]
    rfl
  erw [← (len A).sb_push_monic e.hom_monic,
    ← (len A).sb_push_monic e.hom_monic ((inl _ K).sub F.roll),
    e.hom_monic.push_inf, m, rep_load, sb_roll, sb_roll_top, mul_assoc r,
    ← len_tObj, ← mass_sb]
  exact h K k V

end NFlag
end OAI.NumberTheory.Langlands
