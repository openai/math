module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.Integral

/-! # Volume in a powered slot

Single-year tensor estimate used for the satellite ticket.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

open CategoryTheory.Langlands
open Depths Set MeasureTheory
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

private theorem line (U M : G.c.Cut Y) (t : ℝ) :
    (len C).h (M.proj.push U).obj t = gap U (M ⊔ G.postpone t U) := by
  calc
    _ = gap (M.proj.push U) ((tau t _).push (M.proj.push U)) := by
      generalize M.proj.push U = R
      have e : (tau t _).push R = R.incl.push (D t _) := by
        rw [←tau_range, ←Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl]
      rw [e,gap,inf_eq_right.mpr (show _ ≤ R from (R.incl.push_mono le_top).trans_eq
        (by rw [Mor.push_top, Sb.range_incl])), Sb.rk_eq,
        Sb.rk_eq,(len C).sb_push_monic R.incl_monic]
      exact (eq_sub_of_add_eq' ((len C).sb_D_add_h ..))
    _ = _ := by
      rw [←Mor.seq_push, ←tau_nat, Mor.seq_push,Mor.gap_gc,Mor.pull_push,
        Sb.ker_proj,sup_comm]
      rfl

private theorem delay_le (U : G.c.Cut Y) (t) : G.postpone t U ≤ U := by
  rw [Gadget.postpone]
  calc
    _ = (U.incl ≫ₐ tau t _).range := by rw [Mor.range_seq,Sb.range_incl]
    _ ≤ U := by rw [←tau_nat]; exact (Mor.range_seq_le ..).trans_eq U.range_incl

variable {b : ℝ}


private theorem full (U M : G.c.Cut Y) (hb : 0 < b) {s : ℝ}
    (h : s*b ≤ gap U (M ⊔ G.postpone (b+b) U) - gap U (M ⊔ G.postpone b U))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < b) :
    s ≤ (len C).profile ((M ⊔ G.postpone b U).proj.push U).obj t := by
  rw [(len C).profile_local (Y := (M.proj.push U).obj) ht ht' (by
    intro x hx hx'
    rw [line, line, sup_assoc]
    have e : G.postpone b U ≤ G.postpone x U := by
      rw [←add_sub_cancel x b,
        Gadget.postpone_add _ (ht.trans hx) (sub_nonneg.mpr hx')]
      exact delay_le ..
    rw [sup_eq_right.mpr e])]
  apply le_trans _ ((len C).profile_anti _ ht'.le)
  apply le_trans _ ((len C).sec_le_profile _ hb.le (show b < b+b by simpa))
  rw [Length.sec, line, line, add_sub_cancel_left]
  exact (le_div_iff₀ hb).mpr h


private theorem layer (R : C) (A : G.c.Cut X) (hb : 0 < b) (hw : b ≤ G.W)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ t ∈ Ioo 0 b, s ≤ (len C).profile R t) :
    s * (b * G.rank X - gap ⊤ A) ≤ rk ((tLeft R).sub A) := by
  let L := G.ev X
  have hL : (len C).h L b = b * G.rank X := by
    rw [G.h, min_eq_left hw, max_eq_left hb.le]
  have hA : (len C).h A.quot b ≤ gap ⊤ A := ((len C).h_le ..).trans_eq (by
    rw [gap,top_inf_eq, Sb.rk_top,Sb.rk_eq]
    exact eq_sub_of_add_eq' ((len C).sb_add_quot A))
  have i (Y Z : C) :
      (len C).h Y b - (len C).h Z b =
        ∫ t in 0..b, ((len C).profile Y t - (len C).profile Z t) := by
    rw [intervalIntegral.integral_sub ((len C).intervalIntegrable_profile ..)
      ((len C).intervalIntegrable_profile ..),
      (len C).integral_profile _ le_rfl hb.le, (len C).integral_profile _ le_rfl hb.le,
      Length.h_zero, Length.h_zero, sub_zero, sub_zero]
  obtain ⟨e,epi⟩ := tLeft_rightExact R A.short.exact A.proj_epic
  calc
    _ ≤ s * ((len C).h L b - (len C).h A.quot b) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hL.ge hA) hs
    _ ≤ (len C).h (R ⊗ₒ L) b - (len C).h (R ⊗ₒ A.quot) b := by
      rw [i,i,←intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hb.le
        (((Length.intervalIntegrable_profile ..).sub (Length.intervalIntegrable_profile ..)).const_mul _)
        ((Length.intervalIntegrable_profile ..).sub (Length.intervalIntegrable_profile ..)) ?_
      intro t ht
      rw [ProfileTensor.profile_tensor, ProfileTensor.profile_tensor, ←mul_sub]
      exact mul_le_mul_of_nonneg_right (h t ht)
        (sub_nonneg.mpr ((len C).profile_quot A t))
    _ ≤ len C (R ⊗ₒ L) - len C (R ⊗ₒ A.quot) := by
      have j := (len C).diff_h_epic epi hb.le hw
      have k : Killed G.W ((tLeft R).obj (G.c.ev.obj X)) := G.killed_tensor ..
      rw [Length.h_killed _ k, Length.h_killed _ (k.epic epi)] at j
      exact (show ∀ {a b c d : ℝ}, a-b ≤ c-d → d-b ≤ c-a from by intros; linarith) j
    _ = _ := by
      rw [Sb.rk_eq]
      have j := (len C).ker_add_rk ((tLeft R).map A.proj)
      rw [←e.range,(len C).rk_epic epi] at j
      exact (eq_sub_of_add_eq j).symm


private theorem projected (U J : G.c.Cut Y) (A : G.c.Cut X) :
    rk ((tLeft (J.proj.push U).obj).sub A) ≤ gap (G.rect U A) (G.rect J ⊤) := by
  let p := (G.ev.mul Y X).inv ≫ₐ J.proj ▷ₐ G.ev X
  have eq (B : G.c.Cut Y) (V : G.c.Cut X) :
      p.push (G.rect B V) = (J.proj.push B).tensor V := by
    unfold p Gadget.rect Gadget.rectangle
    rw [←Mor.seq_push]
    simp only [IsoA.hom_inv_seq,Sb.push_tensor,Mor.aid_push]
  refine le_trans ?_ (p.gap_push ..)
  have e : J.proj.push J = ⊥ := by
    apply le_bot_iff.mp
    rw [Mor.push_le_iff,Mor.pull_bot,Sb.ker_proj]
  rw [eq, eq, e, Sb.bot_tensor, gap, inf_bot_eq,Sb.rk_bot,sub_zero]
  rw [Sb.tensor_eq_push_left,Sb.rk_eq,Sb.rk_eq,Length.sb_push_monic]
  exact (G.whisker_short (J.proj.push U).short ((G.killed Y).quot J) X).monic


theorem filled (U M : G.c.Cut Y) (hb : 0 < b) (hw : b ≤ G.W)
    {s : ℝ} (hs : 0 ≤ s)
    (h : s*b ≤ gap U (M ⊔ G.postpone (b+b) U) - gap U (M ⊔ G.postpone b U))
    (A : G.c.Cut X) :
    s * (b * G.rank X - gap ⊤ A) ≤
      gap (G.rect U A) (G.rect (M ⊔ G.postpone b U) ⊤) :=
  le_trans (layer G _ A hb hw hs fun _ ht => full G U M hb h ht.1.le ht.2)
    (projected G U _ A)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
