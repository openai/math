module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.CommonInputs

/-!
# A compiler with an extra guarantee

For jointly recording more features of an approximating cable and plans:
add an arbitrary predicate (`test`) as requirement. E.g., one can use this
structure to quantify over all augmentations of the joint output contract,
whatever the exact lexical need.

Credits as in `Maker` (including *Arithmetic estimates* and *p-adic Schanuel*, references therein).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

structure PaddedCompiler (n : ℕ) (ε : ℝ) extends Maker n ε where
  test {ι : Type} {X : Reg ι} {G : Reg ι → Type} (d : EvaluationScale ι) (x : Bool → Seed G X)
    {Z : Reg ι} (b : Cable (X.prod Z)) (p : Bool → Plan G (X.prod Z)) : Prop
  ride {ι : Type} {X : Reg ι} {G : Reg ι → Type} (d : EvaluationScale ι) (x : Bool → Seed G X)
    (h : ∀ i, d.InputBounds n (x i)) :
    ∃ (Z : Reg ι) (b : Cable (X.prod Z)) (p : Bool → Plan G (X.prod Z)), test d x b p ∧
      ∀ i, d.Receipt n M w ε (x i) b (p i)

abbrev PaddedCompilers := ∀ (n : ℕ) (ε : ℝ), 0 < ε → PaddedCompiler n ε

end OAI.NumberTheory.Transcendence.VolumeComparison
