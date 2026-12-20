/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
import Mathlib.Algebra.QuadraticDiscriminant

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Token

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

open Stage Tariff

theorem quad_cs {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (h : EC.Quadratic f) (n : ∀ x, 0 ≤ f x) (x y : A) :
    (f (x+y) - f x - f y)^2 ≤ 4*f x * f y := by
  change (h.diff x y)^2 ≤ _
  rw [← sub_nonpos,← discrim]
  refine discrim_le_zero (fun t => ?_)
  induction t using (Rat.denseRange_cast (𝕜:=ℝ)).induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih t =>
    rw [Rat.cast_def]
    field_simp
    have e := h.diff_apply (t.num • x) (t.den • y)
    rw [h.zsmul,h.nsmul,map_nsmul,h.symm (t.num • x),map_zsmul,h.symm y x] at e
    rw [nsmul_eq_mul,zsmul_eq_mul] at e
    linarith [n (t.num • x + t.den • y)]

theorem q_cs (z w : Ink) :
    (R.q (z+w) - R.q z - R.q w)^2 ≤ 4*R.q z * R.q w := by
  have s : (tint C.E (z+w) - tint C.E z - tint C.E w)^2 ≤
      4*tint C.E z * tint C.E w := by
    standardize; rw [map_add]; exact quad_cs C.E.height_quad C.E.height_nonneg _ _
  unfold q
  rw [←sub_div, ←sub_div, ←mul_sub, ←mul_sub, div_pow,mul_pow]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left s (sq_nonneg _)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

/-- Replace an original label by a new one at negligible cost. -/
structure Repaint (z w : Ink) : Prop where
  old : R.Mark z
  paint : Paint C.E w
  tiny : S.r.Tiny (R.q (w-z))

variable {R} {z w : Ink}

theorem Mark.self (m : R.Mark z) : R.Repaint z z :=
  ⟨m,m.paint,by rw [show z-z=0 by standardize; simp,q_zero]; trop -triggers⟩

namespace Repaint
variable (h : R.Repaint z w)
include h

theorem approx : R.q w =ₐ[S.r.v] R.q z := by
  have s := R.q_cs z (w-z)
  rw [show z+(w-z)=w by standardize; simp] at s
  trop -triggers only [s,h.old.small,h.tiny,R.below]

theorem fresh : R.Mark w := ⟨h.paint,by trop -triggers only [h.approx,h.old.small,R.below]⟩

theorem charge : R.charge w =ₐ[S.D.r] R.charge z := by
  rw [h.fresh.eq,h.old.eq]
  rtrop only [h.fresh.small,h.old.small,h.approx,R.below]

theorem sub {z' w'} (k : R.Repaint z' w') : R.Repaint (z-z') (w-w') := by
  refine ⟨h.old.sub k.old,h.paint.sub k.paint,?_⟩
  rw [show w-w'-(z-z')=(w-z)+(-(w'-z')) by standardize; abel]
  have b := R.q_add (w-z) (-(w'-z'))
  rw [q_neg] at b
  trop -triggers only [b,h.tiny,k.tiny,R.q_nn ((w-z)+(-(w'-z')))]


theorem gap : R.Mark (w-z) := h.fresh.sub h.old

theorem free (x : C.Loop) : S.Free S.r (flash S x (w-z)) := by
  have p : S.Spare (post C.E (tint C.E (w-z))) := by
    rw [post_eq]
    apply Spare.add _ (spare_post S)
    refine ⟨arch_nn (by trop),?_⟩
    rw [amount_arch]
    have m := h.tiny; unfold q at m
    trop only [m]
  apply S.free_of_flow
  rw [← S.adel_zero,flash,(h.gap.works _).sound S.live]
  apply Sign.send S.modest_zero S.modest_zero p
  simpa using C.sign_lamp x h.gap.main

theorem fee (x : C.Loop) (U : S.V.Sub) :
    S.levy.rate ((flash S x (w-z)).image U) ≤ₐ[S.D.r] S.levy.rate U := by
  rtrop only [(h.free x).rate U]

theorem token {x : C.Loop} {U} (u : R.Token x z U) :
    R.Token x w ((flash S x (w-z)).image U) where
  mark := h.fresh
  cost := by
    have f := (h.free x).height (flag_box U) zero_le_one (by trop)
    rw [←flag_move] at f
    rtrop only [u.cost,f,S.height_nn ((flash S x (w-z)).image U).flag,R.high]
  stingy := by rw [flag_move]; exact u.stingy.move (h.gap.works x)

theorem ref {x : C.Loop} {U} (u : R.Token x z U) :
    R.Like (refCut S x w ((flash S x (w-z)).image U)) (refCut S x z U) := by
  refine (h.token u).reference.2.trans
    ((u.stingy.cocycle h.fresh.neg h.gap).trans ?_)
  rw [show -w+(w-z)=-z by standardize; abel]
  exact u.reference.2.symm
