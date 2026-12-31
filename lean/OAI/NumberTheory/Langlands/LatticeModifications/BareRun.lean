module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntrySunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock

/-!
# Bare run via dock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open PIT

theorem bareRunLaw [Bare.Hand] : BareRunLaw where
  pay {_ _ _ v} a h _ _ _ _ _ u q t :=
    (Bare.Hand.ready (v := v) ⟨a, fun i => (h i).dark,fun i => (h i).factor⟩).motion
      _ u q (fun x _ => t x)

end OAI.NumberTheory.Langlands.LatticeModifications
