module

public import OAI.NumberTheory.ShaAV.Poincare.Simple
public import OAI.NumberTheory.ShaAV.Twist.AV

public section

namespace SAV

open OAI.NumberTheory.ShaFiniteness

/-- Implemented by `indexTheory`. -/
class IndexTheory : Prop where
  index (X : AV) [X.Simple] :
    ∃ C : ℕ, ∀ {F K : Amb} [NumberField K] (hF : X.Defined F)
      (T : Twist (X.auto hF)) (d : ℕ) (S : Set X) (u : X),
      S.Nonempty →
      S ≠ Set.univ →
      (∀ x ∉ S, ∃ f ∈ X.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) →
      (∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S) →
      ¬ T.Hard ((Module.finrank ℚ K : ℝ) * ((d : ℝ) + 2) ^ C)

end SAV
