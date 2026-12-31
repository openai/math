module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-! Costs in the wheel before passing to its fog quotient. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open scoped Topology ENNReal
open Filter

variable {I : Type}

/-- Cost of an annual object at full length. -/
def price (g : PIT.Fog I) (i : I) (X : g.C i) : ℝ :=
  (g.p i).factor * len _ X / g.u i

/-- Ultralimit of annual prices. Used primarily on objects of bounded pulse period. -/
def fullCost (g : PIT.Fog I) (X : g.sky) : ℝ≥0∞ :=
  limUnder g.U.f (fun i => ENNReal.ofReal (price g i (X i)))

variable (g : PIT.Fog I)

lemma price_nonneg (i : I) (X) : 0 ≤ price g i X :=
  div_nonneg (mul_nonneg (g.p i).pos.le ((len _).nonneg X)) (g.pos i).le

lemma price_ses {i : I} {X Y Z : g.C i} {f : Mor X Y} {h : Mor Y Z} (e : ShortExactA f h) :
    price g i Y = price g i X + price g i Z := by
  unfold price
  rw [(len _).add e, mul_add, add_div]

lemma price_depth (i : I) (X : g.C i) :
    price g i X = (g.p i).ν X / g.u i + price g i ((g.p i).depth X).range.obj := by
  unfold price
  rw [(g.p i).cost, mul_sub, sub_div]
  exact (sub_add_cancel _ _).symm

lemma price_zero {i : I} {X : g.C i} (e : aid X = 0) : price g i X = 0 := by
  unfold price
  rw [(len _).isZero e, mul_zero, zero_div]

lemma price_limit (X : g.sky) :
    Tendsto (fun i => ENNReal.ofReal (price g i (X i))) g.U.f (𝓝 (fullCost g X)) :=
  (g.U.ultra.map _).le_nhds_lim

lemma fullCost_zero {X : g.sky} (h : ∀ᶠ i in g.U.f, aid (X i) = 0) : fullCost g X = 0 :=
  tendsto_nhds_unique (price_limit g _) <| tendsto_const_nhds.congr' <|
    h.mono fun _ e => by dsimp; rw [price_zero g e, ENNReal.ofReal_zero]

lemma fullCost_add {X Y Z : g.sky}
    (h : ∀ᶠ i in g.U.f, price g i (Y i) = price g i (X i) + price g i (Z i)) :
    fullCost g Y = fullCost g X + fullCost g Z :=
  tendsto_nhds_unique (price_limit g Y) <|
    ((price_limit g X).add (price_limit g Z)).congr' <|
    h.mono fun _ e => by
      dsimp
      rw [e, ENNReal.ofReal_add (price_nonneg g _ _) (price_nonneg g _ _)]

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
