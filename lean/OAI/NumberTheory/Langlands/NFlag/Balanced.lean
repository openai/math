module

public import OAI.NumberTheory.Langlands.NFlag.FlagScale
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.Port.Sub
public import OAI.NumberTheory.Langlands.Port.Tensor

/-! # Balancedness of a port in a flag -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.NFlag

open scoped Ac

variable {A : Ac} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {H V : A} {m : ℕ}

/-- The one-copy trace estimate needed by binary tree and swap arguments. -/
def Balanced (F : NFlag m (Sb V)) (p : Port H V) (D : ℝ) : Prop :=
  ∀ (K : A), 0 < len A K → ∀ L : Sb (H ⊗ₒ K),
    (F.transport (tRight K)).slice ((p.tensor (.refl K)).sub L) ≤
      (mass L / len A (H ⊗ₒ K)) * (F.transport (tRight K)).tr + D * len A (V ⊗ₒ K)

end OAI.NumberTheory.Langlands.NFlag
