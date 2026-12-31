module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.OriginFare
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide

/-!
# Closure of auxiliary price representation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

variable {ι σ : Type} [Finite σ] {L : Lab σ} {M : Lab (Option σ)} {A : Scene L}
variable {m : Seal.Mode} {X : Gadget A M} {p : Regalia ι} {u : ι → σ → ℝ} {v : ℝ} {wage}

theorem Origin.all_prices (h : Origin m X p u v wage) :
    L.base ∈ L.tube ∧ ∀ z ∈ L.tube, PricedOrigin m X z := by
  have := Lab.BookLaw.proved
  exact ⟨L.base_mem, fun _ hz => h.prices hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BP
