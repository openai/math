module

public import OAI.NumberTheory.Langlands.WeilNumber
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fiber
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Complex exponent polygon of a list of Weil numbers
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Analysis.Langlands Extensions

open Multiset

variable {p : ℕ} [Fact p.Prime] {F K : Type} [Field F] [NumberField F] [NormedField K]
local notation "k" => QpBar p

lemma paired_of_weil (v : FinPlace F) (P : k →+* K) (hne : (v.labelFiber P).Nonempty)
    (ι : k →+* ℂ) (q : ℕ) (hq : 1 < q)
    (hn : ∀ Q : k →+* K, padSlope q Q q = 1)
    (s : Multiset k)
    (hs : ∀ a ∈ s, ∃ w : ℤ, HasAllNorm a ((q : ℝ) ^ ((w : ℝ) / 2)))
    (n : ℕ) (b : (F →+* k) → Multiset ℝ) (hc : ∀ τ, (b τ).card = n)
    (hb : ∀ Q : k →+* K, (s.map (padSlope q Q)).MajorizedBy (orderMean n (v.labelFiber Q) b)) :
    s.Paired (complexExp q ι) (padSlope q P)
      (orderMean n Finset.univ b) (orderMean n (v.labelFiber P) b) := by
  obtain ⟨j⟩ := exists_padic_complex_equiv p
  refine paired_of_fiber v P hne (conjugationOf j).symm _ _ (padSlope q) ?_ n b hc hb
  intro Q a ha
  obtain ⟨w, hw⟩ := hs a ha
  rw [hw.complexExp_weil hq, add_halves]
  exact hw.add_conjugate_slope_weil hq j Q (hn Q) (apply_conjugationOf j a)

end OAI.NumberTheory.Langlands.WeightMonodromy
