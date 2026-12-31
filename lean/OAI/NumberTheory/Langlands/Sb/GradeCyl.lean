module

public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Cylinders on grades

For an interval in the second factor: rank-scaled subobject map from the first factor
to cuts in that grade. Natural for pullback in the second factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {X X' Y Y' : C}

section

variable [TensorRightExact C]

theorem boxPlus_projR (U : Sb X) (V : Sb Y) :
    U.boxPlus V = (X ◁ₐ V.proj).pull ((tRight V.quot).sub U) := by
  have h : (X ◁ₐ V.proj).push ((tRight Y).sub U) = (tRight V.quot).sub U := by
    rw [← tensor_top, push_tensor, Mor.aid_push, Mor.push_top, V.proj_epic.range, tensor_top]
  rw [← h, Mor.pull_push, boxPlus, (tLeft_rightExact _).sub_eq_ker_proj]
  rfl

theorem boxPlus_projL (U : Sb X) (V : Sb Y) :
    U.boxPlus V = (U.proj ▷ₐ Y).pull ((tLeft U.quot).sub V) := by
  have h : (U.proj ▷ₐ Y).push ((tLeft X).sub V) = (tLeft U.quot).sub V := by
    rw [← top_tensor, push_tensor, Mor.aid_push, Mor.push_top, U.proj_epic.range, top_tensor]
  rw [← h, Mor.pull_push, boxPlus, (tRight_rightExact _).sub_eq_ker_proj, sup_comm]
  rfl

end

section

variable [TensorExact C]

theorem boxPlus_pullL (f : Mor X X') (U : Sb X') (V : Sb Y) :
    (f ▷ₐ Y).pull (U.boxPlus V) = (f.pull U).boxPlus V := by
  rw [boxPlus_projR, boxPlus_projR, ← Mor.seq_pull, wr_seq_wl, ← wl_seq_wr, Mor.seq_pull,
    (tRight_exact _).sub_pull]
  rfl

theorem boxPlus_pullR (U : Sb X) (g : Mor Y Y') (V : Sb Y') :
    (X ◁ₐ g).pull (U.boxPlus V) = U.boxPlus (g.pull V) := by
  rw [boxPlus_projL, boxPlus_projL, ← Mor.seq_pull, wl_seq_wr, ← wr_seq_wl, Mor.seq_pull,
    (tLeft_exact _).sub_pull]
  rfl

theorem boxPlus_pull (f : Mor X X') (g : Mor Y Y') (U : Sb X') (V : Sb Y') :
    (f ⊗ₐ g).pull (U.boxPlus V) = (f.pull U).boxPlus (g.pull V) := by
  rw [← wl_seq_wr, Mor.seq_pull, boxPlus_pullL, boxPlus_pullR]

end

def grCol (U : Sb X) (A B : Sb Y) : Sb (X ⊗ₒ Y) :=
  grCut ((tLeft X).sub A) ((tLeft X).sub B) ((tRight Y).sub U)

theorem grCol_eq (U : Sb X) {A B : Sb Y} (hab : A ≤ B) :
    U.grCol A B = U.boxPlus A ⊓ (tLeft X).sub B :=
  grCut_alt ((tLeft X).sub_mono hab) _

theorem grCol_tensor [TensorExact C] (U : Sb X) (A B : Sb Y) :
    U.grCol A B = U.tensor B ⊔ (tLeft X).sub A := by
  rw [grCol, grCut, tensor_eq_inf]

theorem grCol_sup [TensorExact C] (U V : Sb X) (A B : Sb Y) :
    (U ⊔ V).grCol A B = U.grCol A B ⊔ V.grCol A B := by
  rw [grCol_tensor, grCol_tensor, grCol_tensor, sup_tensor]
  rw [sup_sup_sup_comm (U.tensor B) ((tLeft X).sub A) (V.tensor B), sup_idem]

theorem grCol_pull [TensorExact C] (U : Sb X) (f : Mor Y Y')
    {A B : Sb Y'} (hab : A ≤ B) :
    (X ◁ₐ f).pull (U.grCol A B) = U.grCol (f.pull A) (f.pull B) := by
  rw [grCol_eq _ hab, Mor.pull_inf, boxPlus_pullR, grCol_eq _ (f.pull_mono hab),
    (tLeft_exact _).sub_pull]; rfl

variable [Measured C] [TensorMeasured C] {A B : Sb Y}

theorem rk_grCol (U : Sb X) (hab : A ≤ B) :
    rk (U.grCol A B) = rk ((tLeft X).sub A) + (rk B - rk A) * rk U := by
  rw [grCol, ← sub_eq_iff_eq_add', rk_grCut_sub ((tLeft X).sub_mono hab), rk_cyl_inf, rk_cyl_inf]
  ring

theorem gap_grCol (U V : Sb X) (hab : A ≤ B) :
    gap (U.grCol A B) (V.grCol A B) = (rk B - rk A) * gap U V := by
  rw [gap_eq, ← grCol_sup, rk_grCol _ hab, rk_grCol _ hab, gap_eq]
  ring

theorem dist_grCol (U V : Sb X) (hab : A ≤ B) :
    dist (U.grCol A B) (V.grCol A B) = (rk B - rk A) * dist U V := by
  rw [dist_eq_rdist, rdist, dist_eq_rdist, rdist, gap_grCol _ _ hab, gap_grCol _ _ hab, mul_add]

end OAI.NumberTheory.Langlands.Sb
