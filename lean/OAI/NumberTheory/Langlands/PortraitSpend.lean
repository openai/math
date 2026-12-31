module

public import OAI.NumberTheory.Langlands.Portrait.PortraitFace
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.Length.WindowRank
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Thickness estimate for a finite family

Project windows of faces, summing the images. Spending depth H-h leaves at least
h times the residue-rank, measured just for the **sum** (overlap allowed).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open Filter
universe u

private theorem descend_range {C D : Ac} [Abel D] (F : AF C D)
    {A B E : C} (i : Mor A E) (j : Mor B E) :
    (F.map (bip.desc i j)).range = (F.map i).range ⊔ (F.map j).range := by
  rw [← (F.bipIso _ _).inv_epic.range_seq, AF.bipIso_desc, bip.range_desc]

variable [ResidueKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {A B : FB C}

theorem mul_rk_res_le_rk_win (g : Mor A B) (h : ℝ) :
    h * (len (Residue C)).rk ((res C).map g) ≤ (len C).rk ((win h).map g) := by
  rcases le_or_gt h 0 with e|e
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg e (Length.rk_nonneg ..))
      (Length.rk_nonneg ..)
  · rw [← le_div_iff₀' e]
    apply le_of_tendsto (rk_res g)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds e)] with a (k : a < h)
    exact (len C).mono_wr g k.le

theorem mul_rk_res_le_spend (g : Mor A B) {h H : ℝ} (k : h ≤ H) :
    h * (len (Residue C)).rk ((res C).map g) ≤
      (len C).rk ((win H).map g ≫ₐ tau (H - h) (win H B)) := by
  rw [← down_up B k, ← Mor.seq_assoc, Length.rk_seq_monic _ _ (monic_up B k),
    ← down_nat, Length.rk_epic_seq _ (epic_down A k)]
  exact mul_rk_res_le_rk_win g h

namespace Portrait

variable [GenericKit.{u}] [LengthComplete C]
variable {P : FG C} {L : LForm P} {x : L.Cell} (a : Portrait x A) {ι : Type*}

/-- Represent sums of faces and sums of reductions by the same FB arrow. -/
theorem joint_lift (I : Finset ι) (s : ι → Sb P) :
    ∃ (D : FB C) (f : Mor D A),
      (I.sup fun i => a.face (s i)) = ((res C).map f).range ∧
      ∀ d, (I.sup fun i => genRed d (a.iso.inv.push (s i))) = ((win d).map f).range := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨A, 0, by simp, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨D,f,q,r⟩ := ih
    obtain ⟨E,g,hg,e,t⟩ := a.face_spec (s i)
    have v : a.iso.inv.push (s i) = ((gen C).map g).range := by
      rw [← e, frame, Mor.range_seq, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    refine ⟨_, bip.desc g f, ?_, fun d => ?_⟩
    · rw [Finset.sup_insert, t,q, descend_range]
    · rw [Finset.sup_insert, v, genRed_range hg, r, descend_range]

theorem spend (g : Mor A B) (I : Finset ι) (s : ι → Sb P) {h H : ℝ} (k : h ≤ H) :
    h * rk (((res C).map g).push (I.sup fun i => a.face (s i))) ≤
      rk ((tau (H - h) (win H B)).push
        (((win H).map g).push (I.sup fun i => genRed H (a.iso.inv.push (s i))))) := by
  obtain ⟨D,f,q,r⟩ := a.joint_lift I s
  rw [q,r, ← Mor.range_seq, ← Mor.range_seq, ← Mor.range_seq,
    ← AF.map_seq, ← AF.map_seq]
  exact mul_rk_res_le_spend (f ≫ₐ g) k

end Portrait
end OAI.NumberTheory.Langlands
