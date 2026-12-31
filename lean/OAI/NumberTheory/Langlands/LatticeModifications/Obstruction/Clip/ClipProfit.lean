module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Tail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrated profit for clipped tolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Clip

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {H S v c : ℝ} {d : L → ℝ}

lemma range (h : Clip d H S v) (r : Regular d c) : (slope d).InRange (-S) H :=
  r.inRange (fun x => by rw [neg_neg]; linarith only [h.lower x]) h.upper

theorem integral_le (h : Clip d H S v) (r : Regular d c) (hH : 0 < H) (hs : H ≤ S) :
    (∫ t in -S..H, (asDegree d).profit t) ≤
      S * d ⊤ + S^2 / 2 * rk (⊤ : L) + (H^2 + v) * rk (⊤ : L) := by
  let p := (asDegree d).profit
  let n := rk (⊤ : L)
  have int (a b) : IntervalIntegrable p volume a b :=
    (asDegree d).profit_antitone.intervalIntegrable
  have cut (a b m k) (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, ∀ x,
      d x - t * rk x ≤ k - t * m) :
      (∫ t in a..b, p t) ≤ (b-a)*k - (b^2-a^2)/2*m := by
    calc
      _ ≤ ∫ t in a..b, k - t * m :=
        intervalIntegral.integral_mono_on hab (int a b)
          ((continuous_const.sub (continuous_id'.mul continuous_const)).intervalIntegrable ..)
          (fun t ht => (r.profit_eq t).le.trans (h t ht _))
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous (fun t => t * m) by fun_prop).intervalIntegrable ..),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_mul_const, integral_id]

  have a := cut (-S) (-H) n (d ⊤ + v/S*n) (neg_le_neg hs) (by
    intro t ht x
    have k := mul_nonpos_of_nonpos_of_nonneg
      (show H+t ≤ 0 by linarith only [ht.2]) (sub_nonneg.mpr (rk_mono (le_top (a:=x))))
    dsimp only [n]
    linarith only [h.tail x,k])
  have b := cut (-H) 0 0 (d ⊤ + H*n + v/S*n) (neg_nonpos.mpr hH.le) (by
    intro t ht x
    have k := mul_nonneg (show 0 ≤ H+t by linarith only [ht.1]) (rk_nonneg x)
    dsimp only [n]
    linarith only [h.tail x,k])
  have e := cut 0 H n (H*n) hH.le (by
    intro t ht x
    have k := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (rk_mono (le_top (a:=x))))
    dsimp only [n]
    linarith only [h.upper x,k])
  have q := congrArg (· * n) (div_mul_cancel₀ v (hH.trans_le hs).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals (int _ 0) (int _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (int _ (-H)) (int _ _)]
  dsimp only [p,n] at *
  linarith only [q,a,b,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Clip
