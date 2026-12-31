module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Engine
public import OAI.NumberTheory.Langlands.GradeAccess.Tuned
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Many
public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessScore

/-!
# From physical rays to panel

A realized engine is evaluated by physical endpoint-ray-distance
representatives on probability lattices. Some representatives even initially
have independent-level rectangles on joint pages. For many bins we capture
all of the pairwise velocities in grading.

The reading through an access may require visibility. As soon as there is
at least one visible representative for each line, we get a panel in the
access target displaying the reading of **any** representative.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open ProbabilityTheory Gr Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}

variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

abbrev Film (L : I → Type) [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] :=
  ∀ i, Score2 (L i)

/-- Eventually standard-normal. -/
def Star (U : UFrame I) (d : Film L) :=
  ∀ᶠ i in U.f, (d i).law = gaussianReal 0 1

/-- Eventually i.i.d. on a page. -/
def Twins (U : UFrame I) (d e : Film L) :=
  ∀ᶠ i in U.f, (d i).pairLaw (e i) = (gaussianReal 0 1).prod (gaussianReal 0 1)

variable [∀ i, CutOK (L i)]
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Choice of grading base. -/
structure Located (U : UFrame I) (Y Z : Film L) : Prop where
  around : Tendsto (fun i => dist (Y i) (Z i)) U.f (𝓝 0)
  bounded : ∀ᶠ i in U.f, (Y i).Bounded

namespace Engine

variable (e : Engine n M)

abbrev line (b v x) := (e.graph b).line v x

structure Realized (U : UFrame I) (Z : Film L) (tell : Film L → Tits e.X → Prop) : Prop where
  mass : MassOne U L
  star {d ξ} : tell d ξ → Star U d
  speed {d ξ} : tell d ξ → Tendsto (fun i => dist (d i) 0) U.f (𝓝 (dist ξ 0))
  rays {d d' ξ η} : tell d ξ → tell d' η → ∀ t : ℝ, 0 < t →
    Tendsto (fun i => dist (Z i + (d i).scale t) (Z i + (d' i).scale t)) U.f
      (𝓝 (dist (ξ.ray e.p t) (η.ray e.p t)))
  single (b v) {x : VecN n} : x ≠ 0 → ∃ d, tell d (e.line b v x)
  twins (v) {x y : VecN n} : LinearIndependent ℂ ![x,y] →
    ∃ d d', tell d (e.line .low v x) ∧ tell d' (e.line .low v y) ∧ Twins U d d'

section

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
variable (tell : Film L → Tits e.X → Prop) (g : GradeAccess L A)

def Castable :=
  ∀ b v, ∀ x : VecN n, x ≠ 0 → ∃ d, tell d (e.line b v x) ∧ g.Ready (g.vel d)

def Plays (P : e.Panel A) :=
  ∀ b v, ∀ x : VecN n, x ≠ 0 → ∀ d, tell d (e.line b v x) → P.tone b v x = g.play d

end

def Wins (U : UFrame I) (Y : Film L) (tell : Film L → Tits e.X → Prop) (b : I → Bins) :=
  ∀ {A : Type} [CompleteLattice A] [Ranked A] [CutOK A] (g : GradeAccess L A),
    rk (⊤ : A) = 1 → g.Tuned U Y b → e.Castable tell g → ∃ P, e.Plays tell g P

end Engine

class Theater : Prop where
  many {I : Type} {U : UFrame I}
    {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    {e : Engine n M} {Y Z : Film L} {tell} :
    e.Realized U Z tell → Located U Y Z → ∀ᶠ b in Bins.many U, e.Wins U Y tell b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
