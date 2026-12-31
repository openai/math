module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.Ring
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good

public section
variable {b : Buffet} (g : b.Good)
include g

lemma B : 0 < b.B := (by norm_num : (0:ℝ)<2).trans_le g.largeB
lemma W : 0 < b.W := mul_pos (zero_lt_one.trans_le g.width) g.B

lemma time : 2 ≤ b.D :=
  g.largeB.trans (le_self_pow₀ (by linarith only [g.largeB]) (by omega))

lemma depth : 0 < b.D := by linarith only [g.time]
lemma δ : 0 < b.δ := pow_pos (inv_pos.mpr g.B) _
lemma τ : 0 < b.τ := pow_pos (inv_pos.mpr g.B) _

lemma tiny : b.δ ≤ 2⁻¹ := by
  have h := g.largeB
  rw [Buffet.δ,inv_pow]
  exact inv_anti₀ (by norm_num) (h.trans (le_self_pow₀ (by linarith) (by omega)))

lemma mild : 0 ≤ 1-b.δ-b.δ^2 := by
  linarith only [pow_le_pow_left₀ g.δ.le g.tiny 2,g.tiny]

lemma get : 0 < b.get := mul_pos g.large g.B

lemma cap : 0 < b.cap := mul_pos g.count <|
  add_pos (mul_pos g.tension (zero_lt_one.trans_le g.width)) g.depth

lemma trim : 0 < b.trim := mul_pos g.count <|
  add_pos (mul_pos g.tension (zero_lt_one.trans_le g.width)) zero_lt_one

variable {ρ : ℝ} (h : 0 < ρ)
include h

lemma ask : 0 < b.ask ρ := mul_pos h (mul_pos g.B g.hot)
lemma fee : 0 < b.fee ρ :=
  add_pos_of_pos_of_nonneg (mul_pos g.δ (g.ask h))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (g.ask h).le))

lemma room_pos : 0 < b.room ρ := mul_pos g.room (mul_pos g.depth h)
lemma ceiling : 0 < b.ceiling ρ := mul_pos (mul_pos h g.B) g.cap
lemma floor : 0 < b.floor ρ := mul_pos (mul_pos h g.B) g.trim

omit g h in
lemma long : b.long ρ = b.fee ρ * b.D := by
  simp only [Buffet.long,Buffet.fee,Insertion.raise,Buffet.cold,Buffet.ask,
    add_mul,mul_assoc]

lemma fee_le : b.fee ρ ≤ b.long ρ := by
  rw [long]
  exact le_mul_of_one_le_right (g.fee h).le (by linarith only [g.time])


omit g h in
lemma fx : b.fee ρ = (1+2*b.δ)*(b.δ*ρ*b.B)*b.hot := by
  rw [Buffet.fee, Insertion.raise, Buffet.ask,Buffet.salary]; ring

lemma fee_low : (b.δ*ρ*b.B)*b.hot ≤ b.fee ρ := by
  rw [fx,mul_assoc (1+_)]
  exact le_mul_of_one_le_left (mul_pos (mul_pos (mul_pos g.δ h) g.B) g.hot).le
    (by linarith only [g.δ])

lemma shrink (large : 2*b.hot ≤ b.c*b.γ) :
    (1-b.δ)*b.get ≤ b.get - b.fee ρ / b.room ρ := by
  rw [sub_mul,one_mul,sub_le_sub_iff_left,div_le_iff₀ (g.room_pos h),fx]
  have k : (1+2*b.δ)*b.hot ≤ b.c*b.γ*b.D :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [g.tiny]) g.hot.le)
      (large.trans (le_mul_of_one_le_right (mul_pos g.large g.room).le
        (by linarith only [g.time])))
  rw [mul_right_comm (1+2*b.δ)]
  exact (mul_le_mul_of_nonneg_right k (mul_pos (mul_pos g.δ h) g.B).le).trans <|
    le_of_eq (by rw [Buffet.get,Buffet.room]; ring)

omit h in
lemma cap_le (late : b.Z * b.q ≤ b.D) :
    b.cap ≤ 2*b.N * b.D := by
  rw [Buffet.cap,mul_comm 2, mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left late _) g.count.le

lemma roomy (large : 2*b.N ≤ b.c*b.γ) (late : b.Z * b.q ≤ b.D) :
    b.ceiling ρ ≤ b.get * b.room ρ := by
  have cap := (g.cap_le late).trans (mul_le_mul_of_nonneg_right large g.depth.le)
  exact (mul_le_mul_of_nonneg_left cap (mul_pos h g.B).le).trans <|
    le_of_eq (by rw [Buffet.get,Buffet.room]; ring)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good
