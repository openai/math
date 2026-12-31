module

public import OAI.NumberTheory.Langlands.FRep.PiBoxDefs
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! The external-power coefficient map from P6 ex:allsolutions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.SatakeEq

variable {k : Type} [Field k] {G : Type*} [Group G] (X : FRep k G) {n : ℕ}

/-- Alternating tensor from a wedge. -/
abbrev epsilon (w : ⋀[k]^n X) : X.boxPower n :=
  exteriorPower.toTensorPower k X n w

/-- Coefficient of the alternating tensor in the external tensor power. -/
def detMap (w : ⋀[k]^n X) : Module.Dual k (X.boxPower n) →ₗ[k] ((Fin n → G) → k) where
  toFun ℓ g := ℓ ((X.boxPower n).ρ g (epsilon X w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detMap_apply (w : ⋀[k]^n X) (ℓ) (g) :
    detMap X w ℓ g = ℓ ((X.boxPower n).ρ g (epsilon X w)) := rfl

end OAI.NumberTheory.Langlands.SatakeEq
