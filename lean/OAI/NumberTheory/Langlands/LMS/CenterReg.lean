module

public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.RegMul
import OAI.NumberTheory.Langlands.GA.SGUnit
import Mathlib.Tactic.Linarith

/-!
# Centered points and registers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open scoped SG

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {G : SG} [CenterAPI.{u}]
  (S : LMS C) (F : SGFun G (Row.core C)) {A B : G}

theorem centered_regMul {x : S (F.row A)} {y : S (F.row B)}
    (hx : S.Centered x) (hy : S.Centered y) :
    S.Centered (S.regMul F x y) :=
  S.cen.act _ (S.cen.mul hx hy)

theorem dist_regMul_sq {x x' : S (F.row A)} {y y' : S (F.row B)}
    (hx : S.Centered x) (hx' : S.Centered x')
    (hy : S.Centered y) (hy' : S.Centered y') :
    dist (S.regMul F x y) (S.regMul F x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [regMul, regMul, S.cen.dist_act, S.cen.dist_mul_sq hx hx' hy hy']

theorem eq_of_centered_regUnit {x y : S (F.row G.one)}
    (hx : S.Centered x) (hy : S.Centered y) : x = y := by
  suffices h : ∀ z : S (F.row G.one), S.Centered z → z = 0 from
    (h x hx).trans (h y hy).symm

  intro z hz
  have hl := S.act_regMul_lUnit F z
  rw [GA.lUnit_one] at hl
  have h := S.dist_regMul_sq F hz S.cen.zero S.cen.zero hz
  rw [← S.cen.dist_act (F.iso (.rUnit G.one)), S.act_regMul_rUnit, hl, dist_self,
      dist_comm (0 : S (F.row G.one))] at h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  linarith

end OAI.NumberTheory.Langlands.LMS
