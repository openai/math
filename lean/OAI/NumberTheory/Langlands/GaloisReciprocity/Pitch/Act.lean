module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SceneGeo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling

/-!
# Grounded flags and tame tests

The activators used in the shared pitch argument occupy an extremely small total
high-panel mass; we can spend their lens discrepancy against other panels.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Scale

/-- Owned high-panel cells. Pointwise time masks with controlled number of cuts.
`cut` includes the ends of the panel as needed. -/
def Admissible {K : Sky} (s : Scale) (X : Shape K) : Prop :=
  X.side = .high ∧ X.Regular ∧ s.c / 2 ≤ X.mass ∧ X.mass ≤ s.c ∧
    ∃ (b : Box), s.High b ∧ ∃ cut : Finset ℝ, (cut.card : ℝ) ≤ Real.exp (s.M ^ 110) ∧
      (∀ z, X.thick z = 0 ∨ X.thick z = b.profile z) ∧
      (∀ z z' : K.Z, Together cut z.1.toAdd z'.1.toAdd → X.thick z = X.thick z')

/-- An activation of range [-r,r] with controlled expenditure. -/
def Activated (s : Scale) (g : Geo) (r : ℝ) {A : Alphabet} (y : g.F.board.Flag A) : Prop :=
  0 < r ∧ ∃ (X : Shape g.K) (u : (g.F.slot X).Cut A),
    s.Admissible X ∧ y = g.F.out r u ∧ g.F.fuel u ≤ ↑(r * X.mass)

end Scale

namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U)

/-- Activated at prescribed radius (internal). -/
def Activated (g : I → Geo) (r : I → ℝ) {A : I → Alphabet}
    (y : ∀ i, (g i).F.board.Flag (A i)) : Prop :=
  ∀ᶠ i in U.f, (s i).Activated (g i) (r i) (y i)

/-- Activated at moderate radius. -/
def Grounded (g : I → Geo) {A : I → Alphabet}
    (y : ∀ i, (g i).F.board.Flag (A i)) : Prop :=
  ∃ r, Moderate s.M (U.cls r) ∧ s.Activated g r y

variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

/-- Bounded by a given radius, modulo negligible metric error. -/
def Soft (r : I → ℝ) (F : ∀ i, Score2 (L i)) : Prop :=
  ∃ G : ∀ i, Score2 (L i),
    (∀ᶠ i in U.f, (G i).InRange (-r i) (r i)) ∧
    Negligible s.M (U.cls fun i => dist (F i) (G i))

/-- Essentially bounded at some moderate radius. -/
def Tame (F : ∀ i, Score2 (L i)) : Prop :=
  ∃ r, Moderate s.M (U.cls r) ∧ s.Soft r F

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
