module

public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.Probability.Langlands.Call
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.TwoPointApartments
public import OAI.NumberTheory.Langlands.RowsOp
public import OAI.NumberTheory.Langlands.BTDual
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Opposite of a local metric system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Rows C] {t : Bool}

namespace Row.Iso

open bip
open scoped Ac

variable {A B D E : Row C.op}

theorem unopFlip_sum (e : A.Iso D) (f : B.Iso E) (h : A.Same B) :
    (e.sum f h).unopFlip = e.unopFlip.sum f.unopFlip h.unop := by
  apply ext
  let a := e.unopFlip.hom
  let b := f.unopFlip.hom
  change desc (a ≫ₐ inl) (b ≫ₐ inr) = bip.map a b
  unfold desc
  rw [← Mor.seq_assoc, ← Mor.seq_assoc snd]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem unopFlip_sumComm (h : A.Same B) :
    (sumComm h).unopFlip = sumComm h.unop := by
  apply ext
  change desc inr inl = lift snd fst
  apply ext_out <;> apply ext_in <;> simp

set_option backward.isDefEq.respectTransparency.types false in
theorem unopFlip_sumAssoc (h : A.Same B) (k : B.Same D) :
    (sumAssoc h k).unopFlip = sumAssoc h.unop k.unop := by
  apply ext
  change desc (desc inl (inl ≫ₐ inr)) (inr ≫ₐ inr) =
    lift (fst ≫ₐ fst) (lift (fst ≫ₐ snd) snd)
  apply ext_out
  case' h₁ => apply ext_out
  all_goals
    apply ext_in
    case _ => simp
    case _ => apply ext_in <;> simp

private def turnShear (A : Row C.op) : Iso ((Same.refl A.unop).sum) ((Same.refl A.unop).sum) :=
  (shear (.refl A) (aid _)).unopFlip

private theorem shear_unopFlip (A : Row C.op) :
    ((turnShear A).symm.trans (sumComm .rfl)) =
      (sumComm (.refl A.unop)).trans (shear .rfl (aid _)) := by
  apply ext
  suffices ∀ X : C, desc inl (inr + aid X ≫ₐ inl) ≫ₐ lift snd fst =
      lift snd fst ≫ₐ lift fst (snd + fst ≫ₐ aid X) from this A.unop.obj
  intro X
  apply ext_out <;> apply ext_in <;> simp [Mor.add_seq, Mor.seq_add]

end Row.Iso

namespace LMS

open Geometry.Langlands Probability.Langlands
open OrderDual

private theorem gap_shear_op (S : LMS C t) (A : Row C.op) (x y : S A.unop) :
    2 * gap (S.sum .rfl x y)
      (S.act (Row.Iso.turnShear A) (S.sum .rfl x y)) = gap y x := by
  rw [← S.gap_act (e := (Row.Iso.turnShear A).symm), S.act_symm_act,
    ← S.gap_act (e := .sumComm .rfl), ← S.act_trans, Row.Iso.shear_unopFlip, S.act_trans,
    S.act_sumComm, S.gap_shear]

theorem rk_dual_neg (S : LMS C t) {A} (x : S A) : rk (toDual x) = -rk x := by
  rw [rk_toDual, Ranked.dualOffset, ite_eq_right, zero_sub]
  rintro ⟨_, b, hb⟩
  have h : rk (shift (0 : S A) (b+1)) ≤ b := hb (Set.mem_range_self _)
  rw [rk_shift, S.mass, S.rk_zero] at h
  linarith

/-- Opposite system: same points, reversed order, reversed shifts and valuations. -/
def op (S : LMS C t) : LMS C.op t where
  Pt A := (S A.unop)ᵒᵈ
  lattice {A} := inferInstance
  ranked {A} := inferInstance
  bt {A} := inferInstance
  complete h A := S.complete h A.unop
  cat h A := S.cat h A.unop
  mass A := S.mass A.unop
  rk_zero A := by
    rw [← toDual_ofDual (0 : (S A.unop)ᵒᵈ), rk_dual_neg]
    change -rk (0 : S A.unop) = 0
    simp
  act e x := toDual (S.act e.unopFlip (ofDual x))
  sum h x y := toDual (S.sum h.unop (ofDual x) (ofDual y))
  mul x y := toDual (S.mul (ofDual x) (ofDual y))
  act_refl x := congrArg toDual (S.act_refl (ofDual x))
  act_zero e := congrArg toDual (S.act_zero e.unopFlip)
  act_trans e f x := congrArg toDual (S.act_trans e.unopFlip f.unopFlip (ofDual x))
  act_sum e f h x y := by
    rw [Row.Iso.unopFlip_sum]
    exact congrArg toDual (S.act_sum e.unopFlip f.unopFlip h.unop (ofDual x) (ofDual y))
  act_sumAssoc h k x y z := by
    rw [Row.Iso.unopFlip_sumAssoc]
    exact congrArg toDual (S.act_sumAssoc h.unop k.unop (ofDual x) (ofDual y) (ofDual z))
  act_sumComm h x y := by
    rw [Row.Iso.unopFlip_sumComm]
    exact congrArg toDual (S.act_sumComm h.unop (ofDual x) (ofDual y))
  sum_zero_zero h := congrArg toDual (S.sum_zero_zero h.unop)
  act_mul e f x y := congrArg toDual (S.act_mul e.unopFlip f.unopFlip (ofDual x) (ofDual y))
  act_mulAssoc x y z := congrArg toDual (S.act_mulAssoc (ofDual x) (ofDual y) (ofDual z))
  act_mulComm x y := congrArg toDual (S.act_mulComm (ofDual x) (ofDual y))
  act_mulOne x := congrArg toDual (S.act_mulOne (ofDual x))
  act_oneMul x := congrArg toDual (S.act_oneMul (ofDual x))
  act_sumMul h x y z := congrArg toDual (S.act_sumMul h.unop (ofDual x) (ofDual y) (ofDual z))
  act_mulSum h x y z := congrArg toDual (S.act_mulSum h.unop (ofDual x) (ofDual y) (ofDual z))
  mul_zero_zero A B := congrArg toDual (S.mul_zero_zero A.unop B.unop)
  rk_act e x := by
    rw [← toDual_ofDual x, rk_dual_neg, rk_dual_neg]
    exact congrArg Neg.neg (S.rk_act e.unopFlip (ofDual x))
  act_shift e x a := congrArg toDual (S.act_shift e.unopFlip (ofDual x) (-a))
  act_mono e _ _ h := ofDual_le_ofDual.mp (S.act_mono e.unopFlip (ofDual_le_ofDual.mpr h))
  rk_sum h x y := by
    have he := congrArg Neg.neg (S.rk_sum h.unop (ofDual x) (ofDual y))
    rw [neg_add, ← mul_neg, ← mul_neg, ← mul_neg] at he
    erw [← toDual_ofDual x, ← toDual_ofDual y, rk_dual_neg, rk_dual_neg, rk_dual_neg]
    exact he
  sum_shift h x y a := congrArg toDual (S.sum_shift h.unop (ofDual x) (ofDual y) (-a))
  sum_sup h x x' y y' :=
    congrArg toDual (S.sum_inf h.unop (ofDual x) (ofDual x') (ofDual y) (ofDual y'))
  rk_mul x y := by
    have he := congrArg Neg.neg (S.rk_mul (ofDual x) (ofDual y))
    rw [neg_add] at he
    erw [← toDual_ofDual x, ← toDual_ofDual y, rk_dual_neg, rk_dual_neg, rk_dual_neg]
    exact he
  shift_mul x y a := congrArg toDual (S.shift_mul (ofDual x) (ofDual y) (-a))
  mul_sup_left x x' y := congrArg toDual (S.mul_inf_left (ofDual x) (ofDual x') (ofDual y))
  sum_interval h x x' y z hx hx' := by
    obtain ⟨p,hp⟩ := S.sum_interval h.unop (x := ofDual x') (x' := ofDual x)
      (y := ofDual y) (z := ofDual z) hx' hx
    exact ⟨toDual p, congrArg toDual hp⟩
  gap_shear {A} x y := by
    erw [← toDual_ofDual x, ← toDual_ofDual y, gap_toDual, gap_toDual]
    exact S.gap_shear_op A (ofDual x) (ofDual y)

variable (S : LMS C t) {A B : Row C}

/-- Read a point in the opposite system. -/
def flip (x : S A) : S.op A.op := toDual x

theorem displacement_flip (x y : S A) :
    displacement (S.flip x) (S.flip y) = displacement y x := displacement_toDual x y

theorem flip_proj (h : A.Same B) (z : S h.sum) :
    S.flip (S.proj h z) = S.op.rest h.op.symm (S.flip (S.act (.sumComm h) z)) := by
  have e : {x | ∃ y, z ≤ S.sum h x y} =
      {x | ∃ y, S.act (.sumComm h) z ≤ S.sum h.symm y x} := by
    ext
    simp [← S.act_sumComm h, act_le_act]
  unfold proj
  rw [e]
  rfl

theorem flip_rest (h : A.Same B) (z : S h.sum) :
    S.flip (S.rest h z) = S.op.proj h.op.symm (S.flip (S.act (.sumComm h) z)) := by
  have e : {y | ∃ x, S.sum h x y ≤ z} =
      {y | ∃ x, S.sum h.symm y x ≤ S.act (.sumComm h) z} := by
    ext
    simp [← S.act_sumComm h, act_le_act]
  unfold rest
  rw [e]
  rfl

theorem Generates.op {S : LMS C t} {P : ∀ {A}, S A → Prop} (h : S.Generates P) :
    S.op.Generates (fun {A} x => @P A.unop (ofDual x)) := by
  intro U hU
  let V : Subsys S :=
   { has := fun x => U.has (S.flip x)
     zero := fun A => U.zero A.op
     act := fun h i => U.act h i.opFlip
     shift := fun hx a => by
       rw [← neg_neg a]
       exact U.shift hx (-a)
     sum := fun h k i => U.sum h k i.op
     mul := fun h k => U.mul h k
     sup := fun h k => U.inf h k
     inf := fun h k => U.sup h k
     proj := fun h _ hx => (S.flip_proj h _).symm ▸ U.rest _ (U.act hx (.opFlip (.sumComm h)))
     rest := fun h _ hx => (S.flip_rest h _).symm ▸ U.proj _ (U.act hx (.opFlip (.sumComm h)))
     closed := fun A => U.closed A.op }
  intro A x
  exact h V (fun _ x hx => @hU _ (S.flip x) hx) (A := A.unop) (ofDual x)

open _root_.MeasureTheory

/-- Direct sums mix displacement laws with the rank fractions. -/
theorem displacement_sum_mix (h : A.Same B) (x x' : S A) (y y' : S B) :
    displacement (S.sum h x y) (S.sum h x' y') =
      ENNReal.ofReal (A.dim / h.sum.dim) • displacement x x' +
        ENNReal.ofReal (B.dim / h.sum.dim) • displacement y y' := by
  have a := (integrable_displacement x x').smul_measure
    (c := ENNReal.ofReal (A.dim / h.sum.dim)) ENNReal.ofReal_ne_top
  have b := (integrable_displacement y y').smul_measure
    (c := ENNReal.ofReal (B.dim / h.sum.dim)) ENNReal.ofReal_ne_top
  have fa := (displacement x x').smul_finite
    (c := ENNReal.ofReal (A.dim / h.sum.dim)) ENNReal.ofReal_ne_top
  have fb := (displacement y y').smul_finite
    (c := ENNReal.ofReal (B.dim / h.sum.dim)) ENNReal.ofReal_ne_top
  refine displacement_eq _ _ (a.add_measure b) fun s => ?_
  have ha := A.dim_pos
  have hb := B.dim_pos
  have hab := h.sum.dim_pos
  rw [callPayoff_add_measure a b, callPayoff_smul_measure, callPayoff_smul_measure,
    callPayoff_displacement, callPayoff_displacement, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← S.sum_shift]
  field_simp
  rw [S.gap_sum]

end LMS
end OAI.NumberTheory.Langlands
