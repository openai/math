module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Formula
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World

/-! # Charter: specifying the setting -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

/-- A reliable library of worlds. -/
def Reliable {p : ℕ} [Fact p.Prime] (L : Library p) : Prop :=
  Background ∧
  ∃ b : Beaker p, Standard b ∧
    ∀ (F : Type) [Field F] [NumberField F],
      (L F).Basics ∧
      ∀ v : FinPlace F, Sound b ((L F).view v)

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
