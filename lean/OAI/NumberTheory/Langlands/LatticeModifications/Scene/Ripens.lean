module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vested
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab _root_.Filter


variable {σ I : Type} {L : Lab σ} {d : Direction L}

/-- Estimate inside the window for a family of passbooks. -/
def Ripens (U : UFrame I) {B : I → Scene L} {R : Type}
    (w : R → ∀ i, (B i).seed.Obj → Prop) (P : ∀ i, (B i).Passbook d) :=
  ∀ r, ∃ K : ℝ, ∃ δ : I → ℝ, Tendsto δ U.f (nhds 0) ∧
    ∀ᶠ i in U.f, ∀ x, w r i x → (P i).till.Vested ((P i).seed.obj x) K (δ i)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
