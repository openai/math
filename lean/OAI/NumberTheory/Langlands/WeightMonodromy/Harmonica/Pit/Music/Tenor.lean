module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit.Music.Bass
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobilityClosure
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Paying for the Budget
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField ArithmeticGeometry.Langlands.Word RankMotion

namespace Pit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K}

namespace Music

variable {m : ℕ} {H α μ d T q l S : ℝ} (g : Music c R m H α μ d T q l S)
include g


private lemma pair : PairAccuracy (T^3) m (1/16) (tol q) := by
  have := g.year
  refine @pairAccuracy _ (by positivity) m (1/16) (T^5)⁻¹ (tol q) (by positivity)
    (by tropical [g.time]) (by unfold tol X; positivity) ?_
  have c0 : 5 * (1 + 4 * 4^(m+1) * T^3 / (T^5)⁻¹) ≤ T^40 := by
    tropical [g.time,g.clipA]
  have c1 := (pow_le_pow_left₀ (by positivity) c0 (m+1)).trans g.ballast
  tropical unfold [tol] [g.time,g.dawn,c1,g.clipB,show 0 < (2:ℝ)^(m+1) by positivity]

private lemma aud : Audible R T ((slack T)^2) (slack T) (r q) 0 := by
  simp only [Audible,stairError,stairNoise,Nat.cast_zero,mul_zero,sqrt_zero,zero_add]
  tropical unfold [slack,noise] [g.time,g.pages,g.density]


private lemma tape : Cassette m T ((slack T)^2) := by
  constructor
  · exact g.multi
  · have e : 3 * noise T ((slack T)^2) ≤ 1/2 := by tropical unfold [slack,noise] [g.time,g.pages]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · tropical unfold [slack,hiss] [g.time,g.pages,g.multi,g.quota]
  · tropical unfold [slack,noise] [g.time,g.pages,g.multi,g.quota]

private lemma fee :
    Calibrated.fee (Fintype.card R.ι) T ((slack T)^2) (cost c (r q)) ≤ 1/2 := by
  have h : cost c (r q) ≤ √(200 * r q * S) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left g.postage_le
      (mul_nonneg (by norm_num) g.rate.1.le))
  tropical unfold [slack,hiss,Calibrated.fee] [g.time,g.rate,h,g.pages,g.density]

private lemma pop :
    m * Radio.crackle T ((slack T)^2) (T^3) (bill c m * r q) ≤ 1/8 := by
  tropical unfold [slack,noise,Radio.crackle] [g.time,g.rate,g.pages,g.bill_le,g.quota,bill_nonneg (m:=m) c]

public theorem budget :
    Budget c R (feeCap c R H) (box c H q) m 0 (r q) T q l (slack T) T
      (T^3) (tol q) (bill c m * r q) where
  big := g.big
  one := le_add_of_nonneg_left (sqrt_nonneg _)
  hole := g.hole
  cassette := g.tape
  audible := g.aud
  fee := g.fee
  low := by rw [far_id]; tropical unfold [slack] [g.time,g.range]
  high := by rw [exp_neg,← sqX]; tropical unfold [slack] [g.time,g.dawn]
  vol := g.year
  pos := by tropical unfold [slack] [g.time]
  small := by tropical unfold [slack] [g.time]
  defect := by rw [far_id]; tropical unfold [tol] [g.time,g.range]
  acc := g.pair
  crackle := g.pop
  clip := by tropical [g.time]
  traffic := mul_nonneg (bill_nonneg c) g.rate.1.le

end Music

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
