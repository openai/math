module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Decode
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Loom sizes and word alphabet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Real

/-- One scale for the long words. -/
structure Loom where
  m : ℕ
  s : Spin
  P : ℕ
  M : ℕ
  mh : (2:ℝ)^2048 ≤ m
  huge : 2^2048 ≤ s.u
  room : 2^m ≤ s.u
  brick : (P:ℝ) = s.u^10
  stack : s.d = P^40
  long : (M:ℝ) = s.u^1000000
  wide : (s.A:ℝ) = s.u^1000000000
  fine : (2:ℝ)^s.k = s.u^1000000000000

namespace Loom

open ArithmeticIntersections

variable (p : Loom)

lemma count : (p.s.d:ℝ) = p.s.u^400 := by
  rw [p.stack, Nat.cast_pow, p.brick, ← pow_mul]

lemma one_le : 1 ≤ p.s.u := by growth [p.huge]

lemma pos : 0 < p.s.u := lt_of_lt_of_le zero_lt_one p.one_le

instance : NeZero p.M := ⟨by growth [p.huge, p.long]⟩

lemma large : 100 ≤ p.P := by growth [p.huge,p.brick]

lemma hasRoom : p.s.Room :=
  ⟨p.huge,p.count.le,p.wide,p.fine.ge⟩

lemma ok : p.s.OK where
  u := by growth [p.huge]
  d := by growth [p.huge,p.count]
  A := by growth [p.huge,p.wide]
  modest := by growth [p.huge,p.count,p.wide]
  rich := by growth [p.huge,p.count,p.wide,p.fine]

lemma era {ε : ℝ} (he : 2/p.s.u ≤ ε) : p.s.Era ε where
  toOK := p.ok
  large := by growth unfold [Spin.T] [p.huge, he]
  thin := by growth [p.huge,he,p.count,p.wide]
  fine := by growth [p.huge,he,p.count,p.wide,p.fine]

lemma exists_size (m : ℕ) (hm : (2:ℝ)^2048 ≤ m) (U : ℝ) :
    ∃ p : Loom, p.m = m ∧ U ≤ p.s.u := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (max (2^m) U) (2^2048))
      (show (1:ℝ)<2 by norm_num)
  rw [max_lt_iff,max_lt_iff] at hk
  let b := 2^k
  let s : Spin := ⟨2^k,(b^10)^40,(2^k)^1000000000, k*1000000000000⟩
  refine ⟨⟨m,s,b^10,b^1000000,hm,hk.2.le,hk.1.1.le,?_,rfl,?_,?_,pow_mul ..⟩,rfl,hk.1.2.le⟩
  all_goals simp [b,s]

abbrev Col := Fin p.s.d
abbrev Vec := p.Col → ℤ
abbrev Grid' := Grid p.s
abbrev Reel := p.Col → ZMod p.M
abbrev Word := p.Reel × p.Grid'
abbrev Pair := Twin p.m

lemma log_grid : Real.log (Nat.card p.Grid') ≤ √p.s.u := by
  rw [Toric.DyadRoot.card_grid]
  rw [Nat.cast_pow,Nat.cast_ofNat,p.fine,Real.log_pow]
  growth [p.huge]

lemma log_total : Real.log (Nat.card (p.Word × p.Pair)) ≤ p.s.u^500 := by
  simp only [Word, Reel, Pair, Twin, Col, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod]
  rw [Toric.DyadRoot.card_grid]
  push_cast
  rw [p.long,p.fine]
  have h := p.pos
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  growth [p.huge,p.room,p.count]

end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
