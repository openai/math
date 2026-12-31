module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis

/-!
# Year-local authority to earn at a single width

Shared seam for the renewal StepOp tuple issuers. Only `Forge.Reserve`,
no mesh or slope. Each width has its own baton. Works also for a singleton
axis; for mixed boosters we'll use d+1 steps.

-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

variable {I : Type}

/-- Authorization of steps at one width increment, through an inventory
of paying buttons at each year. -/
def Baton (M : Machine I) := ∀ i, ButtonPass (M.R i)

namespace Baton

variable {M : Machine I} (b : Baton M) (s : Station I) (w : Qty)

abbrev allows (i) : ButtonPass (M.R i) := b i

def Stock :=
  ∀ Y : I → Tokens, Forge.Reserve s Y →
    (∀ᶠ i in s.U.f, (Y i).Steps ∧ (Y i).width = w) →
    ∀ᶠ i in s.U.f, ∃ v, (M.bench i).rank v.carrier = 1 ∧ b.allows i (Y i) v

variable {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M}

/-- Credential for a step tuple at a width increment. -/
structure Paid (f : ∀ j, StepOp (Y j) P) : Prop where
  setup : Schedule.SetUp s ⟨w,fun _ ↦ w,()⟩ Y P
  steps : ∀ j, ∀ᶠ i in s.U.f, (Y j i).Steps
  runs : ∀ᶠ i in s.U.f, ∃ v, (Forge.mixer f i).Runs (M.bench i).rank v ∧
    ∀ j, b.allows i (Y j i) (v j)

end Baton

