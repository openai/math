module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral
public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Neutral cut lattice
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle.Semistable

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A : W.Bundle}
variable (h : A.Semistable)

include h

/-- Complete sublattice of neutral cuts. -/
def neutralLattice : CompleteSublattice A.obj.Cut :=
  .ofClosed {X | A.Neutral X} A.neutral_bot h.top
    (fun _ _ => h.sup) (fun _ _ => h.inf) h.isClosed_neutral

theorem mem_neutralLattice (X) : X ∈ h.neutralLattice ↔ A.Neutral X := Iff.rfl

variable {ι : Sort*} {F : ι → A.obj.Cut}

theorem iSup (k : ∀ i, A.Neutral (F i)) : A.Neutral (⨆ i, F i) :=
  h.neutralLattice.iSup_mem k

theorem iInf (k : ∀ i, A.Neutral (F i)) : A.Neutral (⨅ i, F i) :=
  h.neutralLattice.iInf_mem k

end OAI.NumberTheory.ShaFiniteness.WC.Bundle.Semistable
