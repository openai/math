module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbCheap
import OAI.NumberTheory.Langlands.Euler.Poly.PolyLimit

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

open Lab Climb

lemma univar : Univar := by
  intro I l _ p q D d sample
  refine Euler.Poly.tendsto_coeff (Euler.Poly.tendsto_of_values (le_max_right D _)
    (.of_forall fun i => (d i).trans (le_max_left ..)) _
    (Set.infinite_range_of_injective Complex.ofReal_injective) ?_)
  rintro _ ⟨x,rfl⟩
  exact sample x

public theorem climb_proof [BookLaw] [Collapse.RateTheorem] : ClimbLaw where
  works D d c μ := by
    apply Classical.epsilon_spec
    use total D c μ
    intro pos le hc hm σ _ L W bench p safe cert V z hz
    exact (cert.cheap hc hm bench safe).defer bench safe univar pos le (total_nonneg ..) hz

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
