module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI

/-! Two-step periodic exactness. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open _root_.CategoryTheory DG Probe

class OrbitAPI : Prop where
  orbit [PricingAPI] {ι : Type} [Fintype ι]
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
      {X Y : D.triCat} (δ : X ⟶ Y) (ε : Y ⟶ X)
      (litX : s.Lit 0 X) (litY : s.Lit 0 Y)
      (exδε : ∀ x, 0 ≤ x → ExactA (s.map x δ) (s.map x ε))
      (exεδ : ∀ x, 0 ≤ x → ExactA (s.map x ε) (s.map x δ)) :
      ∃ S T, ∃ i : S ⟶ X, ∃ p : X ⟶ T, ∃ j : T ⟶ Y, ∃ q : Y ⟶ S,
        D.triCat.tri i p ∧ D.triCat.tri j q ∧ p ≫ j = δ ∧ q ≫ i = ε

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
