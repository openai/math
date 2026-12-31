module

public import OAI.NumberTheory.Langlands.Law.Port

/-! # A packet condition -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open Law
open scoped Ac

def Pairs {A C : Ac.{0}} [Abel C] [SemTensor C] [Abel A] [Tensor A] [Measured A]
    (J : AF A C) (L : Length C ℝ) (X Y : C) : Prop :=
  ∀ (n : ℕ) (g : Fin n → Mor X Y), AdmissiblePort A (L X) (L Y)
    (fun q => L.rk (∑ i, g i ⊗ₐ J.map (q.arr i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
