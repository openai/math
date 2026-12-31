module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Secure.Trading
import OAI.NumberTheory.Langlands.EN.SunLimit
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Closing Trading
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open EN

theorem tradingAPI : TradingAPI where
  ok _ _ W _ := Secure.trading (W := W)
    { far := fun hx hy _ hv => sun_asymptotic hx hy hv
      own := fun {_} v x {t} ht => by
        rcases ht.eq_or_lt with h | h
        · subst t; simp
        apply mul_left_cancel₀ h.ne'
        rw [← (W.sun v).J_dilate _ _ ht, Solar.J_map_self, dist_dilate_zero _ ht]
        ring
      bound := fun v x y => (le_abs_self _).trans ((W.sun v).abs_J x y) }

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
