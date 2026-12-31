module
public import OAI.NumberTheory.Langlands.PhaseCore

public section

namespace OAI.NumberTheory.Langlands.Price
open MeasureTheory Filter

variable {C : TriCat.{0}} {P : Price C} (h : P.Regular)
include h

lemma Regular.cdf (X : C) (t : ℝ) :
    (P.τ X).real (Set.Iic t) = P.mass (P.lower t X) :=
  tendsto_nhds_unique (P.tendsto_mass_lower X t)
    ((h X t).mono Set.Ioi_subset_Ici_self)

lemma Regular.high_iff_ae {p : ℝ} {X : C} : P.High p X ↔ ∀ᵐ u ∂P.τ X, p < u := by
  rw [(P.cut p X).high_iff, ← P.mass_eq_zero_iff, ← h.cdf, measureReal_eq_zero_iff]
  rw [← Set.compl_Ioi, ← mem_ae_iff]; rfl

end OAI.NumberTheory.Langlands.Price
