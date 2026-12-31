module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.TwinFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Bonus

/-!
# Enlarging strict full tester readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

variable (P) (π : (I → Tokens) → Prop)

/-- Strict bore stamp. -/
abbrev strictBore (b : Boosts P) : Stamp (FullTest.studio P π) := (strict P π).bore b

theorem strictGood [FullTest.SurfaceLaw] (b : Boosts P)
    {p s d} (h : P.x.Age P.U p s d P.F P.m)
    (a : (FullTest.stock P π).Arsenal s) :
    (strictBore P π b).Good 1 :=
  (strict P π).good b ⟨_,_,_,h⟩ (strict_sound P π h a)

theorem strict_abundant : (strict P π).Abundant :=
  Frame.abundant_bonus _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
