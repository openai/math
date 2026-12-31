module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mismatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PingRate
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Matching an Ink pen and an angular error multiplier to a chaining budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}
namespace Breaker

/-- Compatible axis precision with alphabet cost (`m`), grid resolution
(`k`) and angular-error multiplier (`L`). -/
structure Fit (r : Shoal) (b : ℝ) (d m k : ℕ) (L : ℝ) (l : Pen) : Prop
    extends Budget r b d where
  enough : (m : ℝ) ≤ b
  fine : l.mesh ≤ 1/b^8 / 2^k
  tight : 2^musicBits m * L / r.m ≤ 1/b^500

variable {r : Shoal} {b L : ℝ} {d m k : ℕ} {l : Pen}
variable (fit : Fit r b d m k L l)
variable {i : Ink T} [i.Good] (w : Weather i m l)
variable [Finite A] [Nonempty A] (p : Leaf T A X) (f g : A → Fin (2^musicBits m))

open Real

include fit in
private lemma tiny (j : ℕ) (h : mismatch f g ≤ 2^musicBits m * (L * span r j)) :
    mismatch f g ≤ 1/b^400 / (2^j)^16 := by
  rw [span] at h
  refine h.trans ?_
  calc
    _ = 16000 * (2^musicBits m * L / r.m) / (2^j)^16 := by ring
    _ ≤ _ := by grw [fit.tight]; growth [fit.big]

include fit w

private lemma low (j : ℕ) (h : mismatch f g ≤ 2^musicBits m * (L * span r j)) :
    fuzz i.w f g ^ 2 ≤ 1/b^190 / (2^j)^8 := by
  refine (fuzz_sq_mismatch f g i.pos.le).trans ?_
  rw [Nat.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have h1 : i.w ≤ 1 := w.rate.le.trans (pingRate_one w.big)
  grw [tiny fit f g j h, h1]
  · growth [fit.big,fit.enough,musicBits_le m]
  all_goals growth [i.pos]

lemma Fit.match_scan (hf : Fair f) (hg : Fair g)
    (j : ℕ) (hj : j ≤ k)
    (h : mismatch f g ≤ 2^musicBits m * (L * span r j)) :
    (i.scan p f l).call (i.scan p g l) (strike b j) ≤ cost b j := by
  refine (i.call_scan p l (b^20 * (2^j)^3) hf hg ?_ ?_ ?_).trans ?_
  · growth [fit.big]
  · growth unfold [strike] [fit.big,fit.fine,hj]
  · growth unfold [strike] [fit.big,low fit w f g j h]
  · rw [cost,exp_le_exp]
    growth unfold [strike] [fit.big]

end Breaker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
