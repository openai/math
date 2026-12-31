module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerMatch
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Decoder parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Breaker

structure Plan (m : ℕ) (s : Spin) (l : Lens) (sh lg : Shoal) (p : Pen) : Prop extends
    Tuning s l sh lg where
  cap : p.cap = 1
  mesh : p.mesh ≤ 0.000001
  enough : m ≤ s.k
  short : Fit sh (2^m) 1 m s.k (2^m) p
  long : Fit lg (s.u^500) s.d m s.k (s.d * s.u^1000000) p
  step (n : ℕ) : m ≤ n → n < s.k →
    ∃ (A : ℝ) (r : Shoal), r.Room 1 A (A/2^n) (1/(n:ℝ)^2) ∧ Fit r n 1 m s.k 1 p

variable {m k d : ℕ} {A B L b e c : ℝ}

structure Specs (B A : ℝ) (d m : ℕ) (L b e c : ℝ) : Prop where
  big : (2:ℝ)^2048 ≤ B
  few : (d:ℝ) ≤ B
  enough : (m:ℝ) ≤ B
  wide : B^600 ≤ A
  tight : 2^musicBits m * L ≤ A/B^550
  zoom : 0 ≤ b
  fine : A * Real.exp (-b) ≤ 1/B^10
  deep : e ≤ A
  cash : 4/B^4 ≤ c
  pay : e*b ≤ c/2
  cheap : c ≤ 1

lemma Specs.room (h : Specs B A d m L b e c) (p : Pen) (fine : p.mesh ≤ 1/B^8 / 2^k) :
    ∃ r : Shoal, r.Room d A e c ∧ Fit r B d m k L p := by
  let r : Shoal := ⟨⌈A/B^8⌉₊, b, 1/B^4⟩
  have rb : r.b = b := rfl
  have eta : r.η = 1/B^4 := rfl
  have lo : A/B^8 ≤ (r.m:ℝ) := Nat.le_ceil _
  have hi : (r.m:ℝ) ≤ A/B^8 + 1 := (Nat.ceil_lt_add_one (by growth [h.big,h.wide])).le
  have tall : 0 < r.m := by growth [h.big,h.wide,lo]
  have jet : r.jet d A e ≤ c/2 + 1/B^9 := by
    rw [Shoal.jet,rb]
    exact add_le_add h.pay (by growth [h.big,h.few,h.fine])
  refine ⟨r,
    ⟨tall,?_,h.deep,h.zoom,?_,⟨?_,?_⟩,?_,?_⟩,
    ⟨⟨h.big,h.few,tall,eta.ge⟩,h.enough,fine,?_⟩⟩
  · growth [h.big,h.wide,hi]
  · growth [h.big,h.wide,h.fine,hi,rb]
  · growth [eta]
  · growth [eta,h.big]
  · growth [eta,h.big,h.cash,h.wide,h.few,hi,jet]
  · have : 1/B^9 ≤ 1/2 := by growth [h.big]
    linarith [h.cheap]
  · growth [h.big,h.wide,h.tight,lo]

end Breaker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
