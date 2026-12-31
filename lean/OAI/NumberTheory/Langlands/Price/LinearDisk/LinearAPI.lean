module

public import OAI.NumberTheory.Langlands.Price.PolyDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Sharp affine disk bound as in P4 windows:squeezeprice
-/

public section

namespace OAI.NumberTheory.Langlands.Price

class LinearDisk : Prop where
  unit {C : TriCat.{0}} {P : ℂ → Price C} (W : C → ℂ) :
    ContinuousOn P (Metric.ball 0 1) →
    (∀ z, ‖z‖ < 1 → ∀ X, (P z).Z X = (P 0).Z X + z * W X) →
    ∀ X, ‖W X‖ ≤ (P 0).mass X
  initial {C : TriCat.{0}} {P : ℂ → Price C} :
    IsPolyOn P uhp 1 → Initial P 1
  disp {C : TriCat.{0}} {P : ℂ → Price C} :
    IsPolyOn P uhp 1 → ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → z.re = w.re →
    (P z).Disp (P w) (Real.arcsin (|z.im - w.im| / (z.im + w.im)) / Real.pi)

end OAI.NumberTheory.Langlands.Price
