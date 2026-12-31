module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series
public import OAI.NumberTheory.Langlands.AR.Stationary
import OAI.NumberTheory.Langlands.AR.Maps

/-!
# Repeated rows in an arithmetic system
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {J : Type} {n : J → ℝ} {R : AR n} {X Y : R.C}

lemma d_split_join (f : Mor X Y) (g : Mor Y X)
    (e : f ≫ₐ g = aid X)
    (U : Sb (R.gen X)) (V : Sb (R.gen Y))
    (hv : V ≤ (R.gen.map g).ker) :
    R.d Y ((R.gen.map f).push U ⊔ V) = R.d X U + R.d Y V := by
  have ee : R.gen.map f ≫ₐ R.gen.map g = aid _ := by rw [← AF.map_seq,e,AF.map_aid]
  have e0 : (R.gen.map f).pull (R.gen.map g).ker = ⊥ := by
    rw [← Mor.pull_bot,← Mor.seq_pull,ee,Mor.aid_pull]
  apply le_antisymm
  · refine (R.d_push g _).trans_eq ?_
    have ev : (R.gen.map g).push V = ⊥ := by
      apply bot_unique
      rw [Mor.push_le_iff,Mor.pull_bot]
      exact hv
    rw [Mor.push_sup,← Mor.seq_push,ee,Mor.aid_push,ev,sup_bot_eq,
      sup_comm _ V,sup_inf_assoc_of_le _ hv,← Mor.push_inf_pull,e0,inf_bot_eq,Mor.push_bot,sup_bot_eq]
  · have ev : (R.gen.map f).pull V = ⊥ :=
      bot_unique ((Mor.pull_mono _ hv).trans_eq e0)
    refine (R.d_map f U V).trans_eq ?_
    rw [ev,inf_bot_eq,R.d_bot,add_zero]

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series

open scoped Ac

variable {I : Type*} [Finite I]

section
variable {C : Ac} {X Y : C} (S : Series I X Y)

lemma incl_proj_self (i : I) : S.incl i ≫ₐ S.proj i = aid X := by
  simp [incl,proj]

lemma incl_proj_other {i j : I} (h : i ≠ j) : S.incl i ≫ₐ S.proj j = 0 := by
  simp [incl,proj,bipro.incl_proj_ne _ h]
end

variable {J : Type} {n : J → ℝ} (R : AR n) {X Y : R.C}

lemma d_up (S : Series I X Y) (U : Sb (R.gen X)) :
    R.d Y ((S.map R.gen).up U) = Nat.card I • R.d X U := by
  classical
  let := Fintype.ofFinite I
  let q i := (R.gen.map (S.incl i)).push U
  have ind (t : Finset I) : R.d Y (t.sup q) = t.card • R.d X U := by
    induction t using Finset.induction with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi, add_comm,add_smul,one_smul, ← ih, Finset.sup_insert]
      refine R.d_split_join _ _ (S.incl_proj_self i) U _ (Finset.sup_le fun j hj => ?_)
      dsimp only [q]
      rw [← Mor.pull_bot, ← Mor.push_le_iff, ← Mor.seq_push, ← AF.map_seq,
        S.incl_proj_other (ne_of_mem_of_not_mem hj hi),AF.map_zero,Mor.zero_push]
  have e : (S.map R.gen).up U = Finset.univ.sup q := by
    apply eq_of_forall_ge_iff
    intro V
    simp [up_le,q]
  rw [e,ind,Nat.card_eq_fintype_card,Finset.card_univ]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series
