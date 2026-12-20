module
public import OAI.NumberTheory.ShaAV.Line.Bilinear
import Mathlib.Tactic.Ring

/-!
# Quadraticity of symmetric line bundles
-/

public section

namespace SAV.AV
open PV

variable (X : AV) {L : X.Line} (hL : X.cls (X.pull X Neg.neg L) = X.cls L)
variable {S : PV} {x y : S → X}
include hL

theorem cls_neg (hx : S.Reg X x) :
    S.cls (S.pull X (-x) L) = S.cls (S.pull X x L) := by
  have h := cls_pull_congr hL hx
  rwa [← pull_comp X.reg_neg hx] at h

variable [CubeLaw]

theorem cls_parallelogram (hx : S.Reg X x) (hy : S.Reg X y) :
    S.cls (S.pull X (x + y) L) * S.cls (S.pull X (x - y) L) =
      S.cls (S.pull X x L) ^ 2 * S.cls (S.pull X y L) ^ 2 := by
  have h := X.cls_poinc_add L hx hy hy.neg
  rw [add_neg_cancel, poinc_zero, map_one, poinc, poinc, map_div, map_div,
    map_mul, map_mul, X.cls_neg hL hy, div_mul_div_comm] at h
  rw [sub_eq_add_neg, ← mul_pow, ← div_eq_one, pow_two]
  exact h.symm

theorem cls_poinc_self (hx : S.Reg X x) :
    S.cls (X.poinc L S x x) = S.cls (S.pull X x L) ^ 2 := by
  have h := X.cls_parallelogram hL hx hx
  rw [sub_self, show S.pull X 0 L = 1 from S.pull_const X 0 L, map_one, mul_one] at h
  rw [poinc, map_div, map_mul, ← pow_two, h, mul_div_cancel_right]

theorem cls_nsmul (hx : S.Reg X x) (n : ℕ) :
    S.cls (S.pull X (n • x) L) = S.cls (S.pull X x L) ^ (n ^ 2) := by
  induction n with
  | zero =>
    rw [zero_smul, show S.pull X 0 L = 1 from S.pull_const X 0 L]
    simp
  | succ n ih =>
    have h := X.cls_poinc_nsmul L hx hx n
    rw [X.cls_poinc_self hL hx, poinc, map_div, map_mul, ih,
        div_eq_iff_eq_mul, ← pow_mul, ← pow_succ', ← pow_add] at h
    rw [succ_nsmul', show (n+1)^2 = 2*n + (n^2+1) by ring]
    exact h

theorem cls_zsmul (hx : S.Reg X x) (n : ℤ) :
    S.cls (S.pull X (n • x) L) = S.cls (S.pull X x L) ^ (n.natAbs ^ 2) := by
  cases n with
  | ofNat n => simpa using X.cls_nsmul hL hx n
  | negSucc n =>
    rw [negSucc_zsmul, X.cls_neg hL (hx.nsmul _), X.cls_nsmul hL hx]
    rfl

end SAV.AV
