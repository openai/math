module

public import OAI.NumberTheory.Langlands.Hyper.Mark
public import OAI.NumberTheory.Langlands.Hyper.Columns

/-!
# Splitting via column disjointness: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] {U : Type*} [AddCommGroup U] [Module k U]

/-- Vanishing in degrees less than `n`. -/
def Grade.From (g : Grade k U) (n : ℤ) : Prop :=
  ∀ ⦃i⦄, i < n → ∀ ⦃x⦄, g.Homog i x → x = 0

open CategoryTheory

variable {C : Type 1} [SmallCategory C]
  {A : Type} [Ring A] [Algebra k A]
  {P : Type} [AddCommGroup P] [Module k P]
  {J : GrothendieckTopology C}
  {a : DGA k A} {g : Grade k P} {r : Attach a g} {E : Labelled C r}

namespace Labelled.Kernel

/-- Disjointness detects whether a label belongs to K. -/
def Detected (S : E.Kernel) (J : GrothendieckTopology C) : Prop :=
  ∃ (D : Columns J) (M : Perp D E.gen.toSys),
    ∀ i x, M.rel i x x → E.q (D.X i) x ∈ S.K

variable [CharZero k]

/-- A splitting, simultaneously for every choice of global lifts. -/
structure Splitting (S : E.Kernel) (J : GrothendieckTopology C) where
  p : (RingH.signed J E.V).Hom S.rel.dga.coh
  base (x) : p (E.base.onCoh J x) = S.rel.embedding.onCoh x
  left_inverse (L : S.Lift) (x) : p (L.sec.onCoh J x) = x
  acts (m : r.Mark) (x) :
    p (RingH.post (E.act m) x) = (S.markK m).act.onCoh (p x)

end Labelled.Kernel


/-- Column splitting theorem. Note there is no lower bound needed on the actual generator
presheaf, only on label degrees (and the base). -/
class SplitResult : Prop where
  split {k : Type} [Field k] [CharZero k]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {A P : Type} [Ring A] [Algebra k A] [AddCommGroup P] [Module k P]
    {a : DGA k A} {g : Grade k P} {r : Attach a g} {E : Labelled C r} {S : E.Kernel} :
    S.Detected J → a.From 0 → g.From 1 →
      Nonempty (S.Splitting J)

end OAI.NumberTheory.Langlands.Hyper
