module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Cells for transverse amplification

P1 calculus:transverse and variants. We move the active X into a designated slot.
Recursive convention to avoid higher coherence: for the last slot, braid X past
everything at once; otherwise recurse inside prefix.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac} [Tensor C]

/-- Normalizer N followed by n slots X; left associated. -/
def cell (X N : C) : ℕ → C
  | 0 => N
  | n+1 => cell X N n ⊗ₒ X

/-- Move X into slot i. -/
def seat (X N : C) : {n : ℕ} → Fin n →
    IsoA (X ⊗ₒ cell X N (n-1)) (cell X N n)
  | 0, i => Fin.elim0 i
  | 1, _ => tBraid X N
  | n+2, i =>
    if hi : i.val < n+1 then
      (tAssoc X (cell X N n) X).symm.trans
        ((seat X N ⟨i.val, hi⟩).tensor (IsoA.refl X))
    else
      tBraid X (cell X N (n+1))

end OAI.NumberTheory.Langlands.Transverse
