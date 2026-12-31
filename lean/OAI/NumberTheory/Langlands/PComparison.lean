module

public import OAI.NumberTheory.Langlands.QpBar
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Comparison of p-adic coefficient fields
-/

public section

namespace OAI.NumberTheory.Langlands

open Cardinal

variable {E : Type} [Field E] [Countable E]
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem exists_padic_comparison (σ : E →+* QpBar p) (τ : E →+* QpBar ℓ) :
    ∃ ι : QpBar p ≃+* QpBar ℓ, ∀ x, ι (σ x) = τ x :=
  exists_countable_comparison σ τ (aleph0_lt_continuum.trans_eq (mk_padic_algClosure p).symm)
    ((mk_padic_algClosure p).trans (mk_padic_algClosure ℓ).symm)

theorem exists_padic_equiv (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    Nonempty (QpBar p ≃+* QpBar ℓ) := by
  obtain ⟨ι, -⟩ := exists_padic_comparison (algebraMap ℚ (QpBar p)) (algebraMap ℚ (QpBar ℓ))
  exact ⟨ι⟩

end OAI.NumberTheory.Langlands
