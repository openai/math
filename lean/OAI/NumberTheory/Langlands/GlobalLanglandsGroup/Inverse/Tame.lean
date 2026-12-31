module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Support
public import OAI.NumberTheory.Langlands.Tempered

/-!
# Bounds on cuspidal support
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {σ : HilbDual (MGL n (Adele F))}

structure Tame (S : CuspSupport σ) : Prop where
  tempered (i) : (S.D.τ i).loc.Tempered
  shift (i) : |S.D.b i| < 1 / 2
  blocks (v : FinPlace F) : (σ.loc v).toIrr.blocks =
    ∑ i, (((S.D.τ i).loc v).toIrr.nu (S.D.b i)).blocks
  bound (v : FinPlace F) : ∀ s ∈ (σ.loc v).toIrr.blocks, |s.exp| < 1 / 2

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
