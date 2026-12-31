module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Price.IntegralRead

/-!
# Probe lifting API

A rational light gives a sky by evaluating and taking zeroth
cohomology. Display need only hold along a suitable small-height
vertical. With scaled displays, rescale the two prices suitably.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open _root_.CategoryTheory DG Probe

abbrev Sky.ofProbe {ι : Type}
    {D A : DGCat.{0}} [Stable D] [Stable A]
    {d : ι → ℕ} {E : Ac.{0}} {j : D.triCat ⥤ (cat ℚ d A).triCat}
    (hj : TriCat.Exact j) (H : AF A.triCat.ac E) : Sky ι D.triCat E :=
  ⟨fun x => hj.af.seq ((eval_exact _ _ _ x).af.seq H)⟩

class SkyAPI : Prop where
  path [PricingAPI] {ι : Type} [Fintype ι]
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
      s.Path F

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
