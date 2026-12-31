module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Credits
public import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor

/-!
# Billing rectangles

Width windows. Reduction in a rectangle where horizontal cuts are
generic commutes with rectangular intersection; and the sum of the
two cylinders also commutes with reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y Z : FB C} {H : ℝ}

abbrev Strip (X : FB C) := Sb (gen C X)

lemma rk_tensor_strip (s : Strip X) (t : Strip Y) :
    rk (s.tensor t) = rk s * rk t := by
  change (len _).rk _ = _
  rw [(len _).rk_monic (s.incl_monic.tensor t.incl_monic), len_tObj]
  rfl

lemma rk_tensor_genRed (s : Sb (win H X)) (t : Strip Y) :
    rk (s.tensor (genRed H t)) = rk s * rk t := by
  obtain ⟨A,_,f,_,h,rfl⟩ := gen_lift_cut t
  rw [genRed_range h.mono, ← Mor.push_top, ← Mor.aid_push s, ← Sb.push_tensor,
    Mor.aid_push, Sb.rk_eq, (len C).sb_push_monic
      (monic_win_tensor X (killed_win H Y) (h.mono H)), ← Sb.rk_eq,
    rk_tensor_win (killed_win H X)]
  change _ = _ * (len _).rk _
  rw [Length.rk_monic _ h.mono.gen, len_gen]

lemma tensor_genRed (s : Sb (win H X)) (t : Strip Y) :
    s.tensor (genRed H t) = s.tensor ⊤ ⊓ (⊤ : Sb (win H X)).tensor (genRed H t) := by
  refine eq_of_le_of_rk_ge (le_inf (Sb.tensor_mono le_rfl le_top)
    (Sb.tensor_mono le_top le_rfl)) ?_
  rw [rk_tensor_genRed]
  exact (tensor_overlap_bound ..).trans
    (mul_le_mul_of_nonneg_left (thick_genRed ..) ((len C).sb_nonneg _))

set_option backward.isDefEq.respectTransparency.types false in
lemma genRed_screens (H : ℝ) (s : Strip X) (t : Strip Y) :
    genRed (B := X ⊗ₒ Y) H (screens s t) =
      screens (genRed H s) (genRed H t) := by
  have aux (x y : Strip (X ⊗ₒ Y))
      (h : genRed H (x ⊓ y) = genRed H x ⊓ genRed H y) :
      genRed H (x ⊔ y) = genRed H x ⊔ genRed H y := by
    refine Eq.symm (eq_of_le_of_rk_ge (sup_le (genRed_mono _ le_sup_left)
      (genRed_mono _ le_sup_right)) ?_)
    have e := rk_sup_add_rk_inf (genRed H x) (genRed H y)
    rw [← h,rk_genRed,rk_genRed,rk_genRed] at e
    rw [rk_genRed]
    linear_combination max H 0 * rk_sup_add_rk_inf x y - e
  rw [screens,screens,aux,genRed_tensor,genRed_tensor,genRed_top,genRed_top]
  rw [genRed_tensor,genRed_tensor,genRed_top,genRed_top,← tensor_genRed,
    Sb.tensor_top,Sb.top_tensor,← Sb.tensor_eq_inf,genRed_tensor]


set_option linter.unusedSectionVars false

/-- Framing for two registers. -/
abbrev Sash (X Y Z : FB C) := IsoA (X ⊗ₒ Y) Z

namespace Sash

variable (p : Sash X Y Z)

abbrev genMap : Sb (gen C X ⊗ₒ gen C Y) ≃o Strip Z :=
  ((gen C).iso p).sub

abbrev port (H : ℝ) : IsoA (win H X ⊗ₒ win H Y) (win H Z) := (win H).iso p

def box (s : Strip X) (t : Strip Y) : Strip Z :=
  p.genMap (s.tensor t)

def blind (s : Strip X) (t : Strip Y) : Strip Z :=
  p.box s ⊤ ⊔ p.box ⊤ t

lemma rk_box (s : Strip X) (t : Strip Y) : rk (p.box s t) = rk s * rk t :=
  ((len _).sb_push_monic ((gen C).iso p).hom_monic _).trans (rk_tensor_strip ..)

lemma red_box (H : ℝ) (s : Strip X) (t : Strip Y) :
    genRed H (p.box s t) =
      (p.port H).sub ((genRed H s).tensor (genRed H t)) := by
  rw [← genRed_tensor]
  exact genRed_push p.hom_isIso.strictMono ..

lemma red_blind (H : ℝ) (s : Strip X) (t : Strip Y) :
    genRed H (p.blind s t) =
      (p.port H).sub (screens (genRed H s) (genRed H t)) := by
  rw [← genRed_screens,blind,box,box,← map_sup]
  exact genRed_push p.hom_isIso.strictMono ..

lemma inf_pair (H : ℝ) (s : Strip X) (t : Strip Y) :
    genRed H (p.box s t) =
      genRed H (p.box s ⊤) ⊓ genRed H (p.box ⊤ t) := by
  rw [red_box,red_box,red_box,← map_inf,genRed_top,genRed_top]
  exact congrArg _ (tensor_genRed ..)

lemma sup_pair (H : ℝ) (s : Strip X) (t : Strip Y) :
    genRed H (p.box s ⊤ ⊔ p.box ⊤ t) =
      genRed H (p.box s ⊤) ⊔ genRed H (p.box ⊤ t) := by
  rw [← blind,red_blind,screens,map_sup,red_box,red_box,genRed_top,genRed_top]

lemma box_top : p.box ⊤ ⊤ = ⊤ := by rw [box,Sb.top_tensor_top,map_top]
lemma box_bot (s : Strip X) : p.box s ⊥ = ⊥ := by rw [box,Sb.tensor_bot,map_bot]
lemma bot_box (t : Strip Y) : p.box ⊥ t = ⊥ := by rw [box,Sb.bot_tensor,map_bot]
lemma blind_bot (s : Strip X) : p.blind s ⊥ = p.box s ⊤ := by rw [blind,box_bot,sup_bot_eq]
lemma bot_blind (t : Strip Y) : p.blind ⊥ t = p.box ⊤ t := by rw [blind,bot_box,bot_sup_eq]

lemma fin_box {ι : Type*} (I : Finset ι) (s : ι → Strip X) (t : Strip Y) :
    p.box (I.sup s) t = I.sup (fun i => p.box (s i) t) := by
  induction I using Finset.cons_induction with
  | empty => simp [bot_box]
  | cons _ _ _ ih => rw [Finset.sup_cons,Finset.sup_cons,← ih,box,Sb.sup_tensor,map_sup]; rfl

lemma box_fin {ι : Type*} (s : Strip X) (I : Finset ι) (t : ι → Strip Y) :
    p.box s (I.sup t) = I.sup (fun i => p.box s (t i)) := by
  induction I using Finset.cons_induction with
  | empty => simp [box_bot]
  | cons _ _ _ ih => rw [Finset.sup_cons,Finset.sup_cons,← ih,box,Sb.tensor_sup,map_sup]; rfl

end Sash
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
