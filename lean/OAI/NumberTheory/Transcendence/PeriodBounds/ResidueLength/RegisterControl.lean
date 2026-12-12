module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Registry

/-!
# Controls in the fresh rooms

*p-adic Schanuel* supporting assertion (joint controls after recentering).
`ShearControl` is the identity shear pair, `RegisterControl` all tests.
Include explicit approximation error in `PermutationBound`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace Glow

variable [Digit] {A : Arena} (G : Glow A) {X : Type}

def PermutationBound {G : Glow A} (x : G X) (e : Equiv.Perm X) :=
  run e x = x ∧ ∀ y, dist y (run e y) ≤ 2 * dist x y

variable [AddCommGroup X]

def ShearControl [Alphabet X] (x : G X) (l u : ℝ) :=
  run (shear id) (x ⊠ G.tile X l) = x ⊠ G.tile X l ∧
  run (shear id) (G.tile X u ⊠ x) = G.tile X u ⊠ x

structure RegisterControl (x : G X) (l u : ℝ) : Prop where
  lower {Y : Type} [Alphabet Y] (f : X → Equiv.Perm Y) :
    PermutationBound (x ⊠ G.tile Y l) (byKey f)
  upper {Y : Type} [Alphabet Y] (f : Y → X) :
    PermutationBound (G.tile Y u ⊠ x) (shear f)

end Glow

def ControlTransfer : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {A : Arena} (i : F.ShiftRealization A)
    {X : Type} [Alphabet X] [AddCommGroup X]
    (l u : ℝ), 0 ≤ l → l ≤ u →
    (∀ x : i.G X, i.G.ShearControl x l u → i.G.RegisterControl x l u) ∧
    ∀ x : A X, Caps l u x → i.G.RegisterControl (i.G.record x) l u

end OAI.NumberTheory.Transcendence.PeriodBounds
