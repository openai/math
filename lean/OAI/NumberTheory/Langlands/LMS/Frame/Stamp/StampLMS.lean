module

public import OAI.NumberTheory.Langlands.LMS.Frame.Stamp.StampGeo
import Mathlib.Tactic.LinearCombination

/-! # Spectator-stabilized metric system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Frame.Stamp

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

section

variable {A B : Row C} [Rules S]

theorem rank_sum (m : A.Same B) (X : Stamp S A) (Y : Stamp S B) :
    m.sum.dim * rk (sum m X Y) = A.dim * rk X + B.dim * rk Y := by
  obtain ⟨D,x,y,a,b⟩ := X.two Y
  rw [(a.sum b m).rk_eq, a.rk_eq, b.rk_eq, both, S.rk_act]
  have h := S.rk_sum (m.mul .rfl) x y
  rw [← (Row.Iso.sumMul m D).dim_eq, Row.dim_mul, Row.dim_mul, Row.dim_mul] at h
  apply mul_left_cancel₀ D.dim_ne_zero
  linear_combination h

theorem shear (X Y : Stamp S A) :
    2 * gap (act (.shear (.refl A) (aid _)) (sum .rfl X Y)) (sum .rfl X Y) = gap X Y := by
  obtain ⟨D,x,y,a,b⟩ := X.two Y
  have g := a.sum b .rfl
  rw [(g.act _).gap_eq g, a.gap_eq b, ← S.gap_act (.sumMul .rfl D), Rules.via_shear, both,
    S.act_act_symm, S.gap_shear]

theorem interval (m : A.Same B) {X X' : Stamp S A} {Y : Stamp S B} {Z} :
    sum m X Y ≤ Z → Z ≤ sum m X' Y → ∃ T, Z = sum m T Y := by
  obtain ⟨D,x,x',y,z,a,b,c,d⟩ := X.four X' Y Z
  rw [(a.sum c m).le_iff d, d.le_iff (b.sum c m)]
  intro h k
  have h := S.act_mono (.sumMul m D) h
  have k := S.act_mono (.sumMul m D) k
  rw [both, S.act_act_symm] at h k
  obtain ⟨t,ht⟩ := S.sum_interval _ h k
  have eq : z = both m t y := by rw [both, ←ht, S.act_symm_act]
  have e := d.agree d
  rw [eq, Match, Rules.more_both, Rules.again_both, both, both, S.act_inj, S.sum_inj] at e
  obtain ⟨T,p⟩ := issue (show Match t t from e.1)
  exact ⟨T, (d.eq_iff (p.sum c m)).mpr eq⟩

end

variable (S) [Rules S] (v : HasSpectators C)

@[instance_reducible] def sys (v : HasSpectators C) : LMS C where
  Pt := Stamp S
  complete _ := complete v
  cat _ _ := inferInstance
  mass _ := rfl
  rk_zero A := (rep_zero (D := 1)).rk_eq.trans (S.rk_zero _)
  act := act
  sum := sum
  mul := mul
  act_refl X := by
    obtain ⟨D,x,a⟩ := X.single
    exact ((a.act _).eq_iff a).mpr (Rules.via_refl x)
  act_trans e f X := by
    obtain ⟨D,x,a⟩ := X.single
    exact ((a.act _).eq_iff ((a.act e).act f)).mpr (Rules.via_trans e f x)
  act_zero e :=
    (((rep_zero (D := 1)).act e).eq_iff rep_zero).mpr (S.act_zero _)
  act_sum e f m X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    exact (((a.sum b m).act _).eq_iff ((a.act e).sum (b.act f) _)).mpr (Rules.via_sum ..)
  act_sumAssoc m n X Y Z := by
    obtain ⟨D,x,y,z,a,b,c⟩ := X.three Y Z
    exact ((((a.sum b m).sum c _).act _).eq_iff (a.sum (b.sum c n) _)).mpr (Rules.via_sumAssoc ..)
  act_sumComm m X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    exact (((a.sum b m).act _).eq_iff (b.sum a _)).mpr (Rules.via_sumComm ..)
  sum_zero_zero m := by
    refine (((rep_zero (D := 1)).sum rep_zero m).eq_iff rep_zero).mpr ?_
    simp [both]
  act_mul e f X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    exact (((a.mul b).act _).eq_iff ((a.act e).mul (b.act f))).mpr (Rules.via_mul ..)
  act_mulAssoc X Y Z := by
    obtain ⟨D,x,y,z,a,b,c⟩ := X.three Y Z
    exact (((((a.mul b).mul c).act _).rename _).eq_iff (a.mul (b.mul c))).mpr (Rules.via_mulAssoc ..)
  act_mulComm X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    exact ((((a.mul b).act _).rename _).eq_iff (b.mul a)).mpr (Rules.via_mulComm ..)
  act_oneMul X := by
    obtain ⟨D,x,a⟩ := X.single
    exact ((((rep_zero.mul a).act _).rename _).eq_iff a).mpr (Rules.via_oneMul ..)
  act_mulOne X := by
    obtain ⟨D,x,a⟩ := X.single
    exact ((((a.mul rep_zero).act _).rename _).eq_iff a).mpr (Rules.via_mulOne ..)
  act_sumMul m X Y Z := by
    obtain ⟨D,x,y,z,a,b,c⟩ := X.three Y Z
    exact ((((a.sum b m).mul c).act _).eq_iff ((a.mul c).sum (b.mul c) _)).mpr
      (Rules.via_sumMul ..)
  act_mulSum m X Y Z := by
    obtain ⟨D,x,y,z,a,b,c⟩ := X.three Y Z
    exact (((a.mul (b.sum c m)).act _).eq_iff ((a.mul b).sum (a.mul c) _)).mpr
      (Rules.via_mulSum ..)
  mul_zero_zero _ _ := by
    refine (((rep_zero (D := 1)).mul (rep_zero (D := 1))).eq_iff rep_zero).mpr ?_
    simp [weave]
  rk_act e X := by
    obtain ⟨D,x,a⟩ := X.single
    rw [(a.act e).rk_eq, a.rk_eq, via, S.rk_act]
  act_shift e X t := by
    obtain ⟨D,x,a⟩ := X.single
    exact (((a.shift t).act e).eq_iff ((a.act e).shift t)).mpr (S.act_shift ..)
  act_mono e X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    rw [a.le_iff b, (a.act e).le_iff (b.act e)]
    exact fun p => S.act_mono _ p
  rk_sum := rank_sum
  sum_shift m X Y t := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    refine (((a.shift t).sum (b.shift t) m).eq_iff ((a.sum b m).shift t)).mpr ?_
    unfold both
    rw [S.sum_shift, S.act_shift]
  sum_sup m X X' Y Y' := by
    obtain ⟨D,x,x',y,y',a,b,c,d⟩ := X.four X' Y Y'
    refine (((a.sup b).sum (c.sup d) m).eq_iff ((a.sum c m).sup (b.sum d m))).mpr ?_
    unfold both
    rw [S.sum_sup, S.act_sup]
  rk_mul X Y := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    rw [(a.mul b).rk_eq, a.rk_eq, b.rk_eq, weave, S.rk_act, S.rk_mul]
  shift_mul X Y t := by
    obtain ⟨D,x,y,a,b⟩ := X.two Y
    refine (((a.shift t).mul b).eq_iff ((a.mul b).shift t)).mpr ?_
    unfold weave
    rw [S.shift_mul, S.act_shift]
  mul_sup_left X X' Y := by
    obtain ⟨D,x,x',y,a,b,c⟩ := X.three X' Y
    refine (((a.sup b).mul c).eq_iff ((a.mul c).sup (b.mul c))).mpr ?_
    unfold weave
    rw [S.mul_sup_left, S.act_sup]
  sum_interval := interval
  gap_shear := shear

instance [S.Cone] : (sys S v).Cone := ⟨fun _ => inferInstanceAs (BTCone (Stamp S _))⟩

instance [S.Pure] : (sys S v).Pure where
  centered {A} (X : Stamp S A) := by
    obtain ⟨D,x,a⟩ := X.single
    change rk X = 0 → dist (mul X X) 0 ^ 2 = 2 * dist X 0 ^ 2
    rw [a.rk_eq, (a.mul a).dist_eq rep_zero, a.dist_eq rep_zero,
      weave, ← S.act_zero (.four A D A D), S.dist_act]
    exact Pure.centered x

def emb : S.Embedding (sys S v) where
  toFun := unit
  dist_map x y := ((rep_unit x 1).dist_eq (rep_unit y 1)).trans ((pad_iso _ _).dist_eq ..)
  map_zero _ := ((rep_unit 0 1).eq_iff rep_zero).mpr (pad_zero ..)
  map_act e x := (((rep_unit x 1).act e).eq_iff (rep_unit _ 1)).mpr (via_pad ..) |>.symm
  map_shift x t := ((rep_unit _ 1).eq_iff ((rep_unit x 1).shift t)).mpr (S.shift_mul ..)
  map_sum m x y := (((rep_unit x 1).sum (rep_unit y 1) m).eq_iff (rep_unit _ 1)).mpr
    (both_pad ..) |>.symm
  map_mul x y := (((rep_unit x 1).mul (rep_unit y 1)).eq_iff (rep_unit _ _)).mpr
    (Rules.weave_pad ..) |>.symm

end OAI.NumberTheory.Langlands.LMS.Frame.Stamp
