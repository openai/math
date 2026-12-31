module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI

/-! Periodic exactness. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open _root_.CategoryTheory DG Probe

class LoopAPI : Prop where
  triangle [PricingAPI] {ι : Type} [Fintype ι]
      {D A : DGCat.{0}} [Stable D] [Stable A]
      {d : ι → ℕ} {E : Ac.{0}} [Abel E] [Measured E]
      {j : D.triCat ⥤ (cat ℚ d A).triCat}
      {R : Price A.triCat} {H : AF A.triCat.ac E}
      {s : Sky ι D.triCat E}
      (c : R.Complete) (h : R.Zeroth H) (hj : TriCat.Exact j)
      (samples : ∀ x, Nonempty (AI (s.test x) ((Sky.ofProbe hj H).test x)))
      (price : ∀ τ : ℚ, 0 < τ →
        ∃ Q : Price D.triCat,
          Q.Display (Probe.price d ⟨R,c⟩ (fun _ => -1 + τ * Complex.I)) j)
      {X : D.triCat} (δ : X ⟶ X)
      (lit : s.Lit 0 X) (ex : ∀ x, 0 ≤ x → ExactA (s.map x δ) (s.map x δ)) :
      ∃ Y, ∃ f : Y ⟶ X, ∃ g : X ⟶ Y, D.triCat.tri f g ∧ g ≫ f = δ

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
