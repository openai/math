module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Slotwise literal-kernel excess
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def excess {N : Ac.{0}} [Tensor N] (w : Weave N Badge) (c : Cost N) (a : Cell Badge) :=
  (w.cell a).null c - c.rank (w.v a)

/-- Per-slot rank and excess budget on all tests in one box. -/
def Slim {N : Ac.{0}} [Tensor N]
    (T : Tray) (F : Face) (r : Scale) (c : Cost N) (w : Weave N Badge)
    (R M ε : ℝ) :=
  ∀ A m, TestWord F T.kit R A m → ∀ s ∈ F.slots,
    let a := T.cell (A.onSlots {s})
    c.rank (w.v a) ≤ M * r.factor (m.token s) ∧
    excess w c a ≤ ε * r.factor (m.token s)

class SlimKit : Prop where
  slim {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {D : Deck U} {F : Face}
    {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w : ∀ i, Weave (N i) Badge}
    {vol : (Col → ℝ) → ℝ} :
    F.Nonempty → Ready D F r c w vol → ∀ R, ∃ M, 0 < M ∧
      ∀ ε, 0 < ε → ∀ᶠ i in U.f,
        Slim (D.tray i) F (r i).scale (c i) (w i) R M ε


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
