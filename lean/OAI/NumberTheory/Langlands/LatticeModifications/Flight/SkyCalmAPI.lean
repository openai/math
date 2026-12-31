module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI

/-! Negative shifts between lit objects. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open _root_.CategoryTheory DG Probe

class SkyCalmAPI : Prop where
  calm [PricingAPI] {ι : Type} [Fintype ι]
      {C D A : DGCat.{0}} [Stable C] [Stable D] [Stable A]
      {d : ι → ℕ} {E : Ac.{0}} [Abel E] [Measured E]
      {F : C.triCat ⥤ D.triCat} {j : D.triCat ⥤ (cat ℚ d A).triCat}
      {R : Price A.triCat} {H : AF A.triCat.ac E}
      {s : Sky ι D.triCat E}
      (c : R.Complete) (h : R.Zeroth H) (hj : TriCat.Exact j)
      (samples : ∀ x, Nonempty (AI (s.test x) ((Sky.ofProbe hj H).test x)))
      (price : ∀ τ : ℚ, 0 < τ →
        ∃ (P : Price C.triCat) (Q : Price D.triCat),
          P.DirectComplete ∧ Q.DirectComplete ∧ P.Display Q F ∧
          Q.Display (Probe.price d ⟨R,c⟩ (fun _ => -1 + τ * Complex.I)) j) :
      ∀ {X Y}, s.Lit 0 X → s.Lit 0 Y → ∀ k : ℤ, k < 0 → ∀ f : X ⟶ D.triCat.shift Y k, f = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
