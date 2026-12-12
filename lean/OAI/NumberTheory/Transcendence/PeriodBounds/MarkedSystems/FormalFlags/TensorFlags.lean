module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Tensoring flags

*Arithmetic estimates* L19590–3. Elementary linear algebra (on arbitrary finite
coordinate spaces over fields).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Groups Function
open scoped Kronecker

structure Braided (K : Type) [Field K] {p : Type} [DecidableEq p] [Fintype p]
    (H : ModuleFlag K p) : Prop where
  tensor {m : Type} [DecidableEq m] [Fintype m] {F : ModuleFlag K m} :
    F.Good → (F.tensor H).Good ∧ (H.tensor F).Good
  sum {m : Type} [DecidableEq m] [Fintype m] {n : Type} [DecidableEq n] [Fintype n]
      {F : ModuleFlag K m} {G : ModuleFlag K n} :
    F.Good → G.Good → (F.plus G).Good ∧
      (∀ i v, v ∈ (F.plus G).tensor H i ↔
        v ∘ (Equiv.sumProdDistrib _ _ _).symm ∈ (F.tensor H).plus (G.tensor H) i) ∧
      (∀ i v, v ∈ H.tensor (F.plus G) i ↔
        v ∘ (Equiv.prodSumDistrib _ _ _).symm ∈ (H.tensor F).plus (H.tensor G) i)
  steps {m : Type} [DecidableEq m] [Fintype m] {F G : ModuleFlag K m} :
    F.Good → G.Good →
    (F ⊔ G).Good ∧ (F ⊔ G).tensor H = F.tensor H ⊔ G.tensor H ∧
      H.tensor (F ⊔ G) = H.tensor F ⊔ H.tensor G
  induce {m : Type} [DecidableEq m] [Fintype m] {n : Type} [DecidableEq n] [Fintype n]
      (M : Matrix n m K) :
    let I := (1 : Matrix p p K)
    let L := M ⊗ₖ I
    let R := I ⊗ₖ M
    (∀ v w, L *ᵥ vecTensor v w = vecTensor (M *ᵥ v) w) ∧
    (∀ v w, R *ᵥ vecTensor w v = vecTensor w (M *ᵥ v)) ∧
    (Injective M.mulVec → Injective L.mulVec ∧ Injective R.mulVec ∧
      ∀ G : ModuleFlag K n, G.Good → (G.comap M).Good ∧
        (G.comap M).tensor H = (G.tensor H).comap L ∧
        H.tensor (G.comap M) = (H.tensor G).comap R) ∧
    (Surjective M.mulVec → Surjective L.mulVec ∧ Surjective R.mulVec ∧
      ∀ F : ModuleFlag K m, F.Good → (F.map M).Good ∧
        (F.map M).tensor H = (F.tensor H).map L ∧
        H.tensor (F.map M) = (H.tensor F).map R)

/-- Distributivity and commutation with induction. -/
def TensorFlagIdentities : Prop :=
  ∀ (K : Type) [Field K] {p : Type} [DecidableEq p] [Fintype p] (H : ModuleFlag K p),
    H.Good → Braided K H

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
