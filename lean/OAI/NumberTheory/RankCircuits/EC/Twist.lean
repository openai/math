module
public import OAI.NumberTheory.RankCircuits.EC.Cos
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Twist
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma discr_twist (a b d : ℤ) :
    4*(d^2*a)^3 + 27*(d^3*b)^2 = d^6 * (4*a^3 + 27*b^2) := by ring

variable {a b d : ℤ}

namespace Twist
variable {F : Type*} [Field F]

def points (s : Smooth a b F) :
    Points a b F ≃ Option (Σ x : F, {y | y^2 = x^3 + a*x + b}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x,y,(standard.nonsingular s _ _).mp h⟩
  invFun
    | none => .zero
    | some ⟨x,y,hy⟩ => .some x y ((standard.nonsingular s _ _).mpr hy)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

variable {p : Nat.Primes}
local notation "k" => ZMod p.val

lemma trace (s : Smooth a b k) :
    curveTrace (shortCurve a b) p = -∑ x : k, quadraticChar k (x^3 + a*x + b) := by
  have two : ringChar k ≠ 2 := by
    intro h
    apply s.two
    exact_mod_cast ((ringChar.spec k 2).mpr (h ▸ dvd_rfl))
  change p.val + 1 - (Nat.card (Points a b k) : ℤ) = _
  rw [Nat.card_congr (points s),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  simp_rw [← Set.toFinset_card, quadraticChar_card_sqrts two]
  rw [Finset.sum_add_distrib]
  simp

lemma tr_twist (s : Smooth (d^2*a) (d^3*b) k) (hd : (d:k) ≠ 0) :
    curveTrace (shortCurve (d^2*a) (d^3*b)) p =
      quadraticChar k d * curveTrace (shortCurve a b) p := by
  have s' : Smooth a b k := by
    intro h
    apply s
    rw [discriminant,discr_twist,mul_left_comm,Int.cast_mul,
      ← discriminant,h,mul_zero]
  rw [trace s,trace s',mul_neg,Finset.mul_sum,neg_inj]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ _ hd)
  intro x
  change _ = quadraticChar k ((d*x)^3 + _*(d*x) + _)
  rw [show (d*x)^3 + ((d^2*a:ℤ):k)*(d*x) + ((d^3*b:ℤ):k)
    = d^3 * (x^3 + a*x + b) by push_cast; ring, map_mul,map_pow,pow_succ (quadraticChar k d) 2,
    quadraticChar_sq_one hd,one_mul]

end Twist

lemma Base.cos_twist {E : Base} (ha : E.a = E.rad^2*a) (hb : E.b = E.rad^3*b)
    (p) (hp : p ∉ E.bad) :
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace (shortCurve a b) p : ℝ) := by
  have good := E.clean_good p hp
  have hd : (E.rad : ZMod p.val) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff _ p.val _).mp (E.clean_rad _ hp)
  have tr : E.tr p = quadraticChar (ZMod p.val) E.rad * curveTrace (shortCurve a b) p := by
    have s := good.smooth (ZMod p.val)
    unfold Model.tr
    rw [ha,hb] at s ⊢
    exact Twist.tr_twist s hd
  unfold angle
  split
  · rename_i flip
    have neg := quadraticChar_neg_one_iff_not_isSquare (a:=(E.rad : ZMod p.val)) |>.mpr
      (by simpa [Base.flip] using flip)
    rw [Real.cos_add_pi,mul_neg,good.hasse_cos,tr,neg,neg_one_mul,Int.cast_neg,neg_neg]
  · rename_i flip
    have pos := (quadraticChar_one_iff_isSquare hd).mpr (by simpa [Base.flip] using flip)
    rw [good.hasse_cos,tr,pos,one_mul]

end OAI.NumberTheory.RankCircuits.EC
