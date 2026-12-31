module

public import OAI.NumberTheory.Langlands.Stock.Basic
import OAI.NumberTheory.Langlands.SplitExact

/-! # Monos querying a stock -/

public section
namespace OAI.NumberTheory.Langlands.Stock
open scoped Ac

lemma screen_split {K : Ac} [Tensor K] {S} (W : Stock K S) [W.Sound]
    {X Y : W.C} (i : Mor X Y) (m : i.Monic) : i.SplitMono := by
  have d := i.range.short.epic
  have e : ShortExactA i i.range.proj := ⟨m,i.exact_range,d⟩
  obtain ⟨s,k⟩ := Sound.split _ d
  obtain ⟨r,h,_⟩ := e.left_of_right_split s k
  exact ⟨r,h⟩

end OAI.NumberTheory.Langlands.Stock
