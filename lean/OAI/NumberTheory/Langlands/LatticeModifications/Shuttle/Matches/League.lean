module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# A marker inversion criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

namespace Matches

open Filter
open scoped Ac


/-- Loss and deficit at an ordinary heart arrow. -/
def miss {A : Ac.{0}} [Abel A] [Measured A] {X Y : A} (f : Mor X Y) :=
  len A Y - (len A).rk f

def bill {A : Ac.{0}} [Abel A] [Measured A] {X Y : A} (f : Mor X Y) :=
  len A X - (len A).rk f + miss f

structure Shot (a b : Heart) where
  src : AF a.C b.C
  dst : AF a.C b.C
  g : AT src dst

variable {I : Type} (U : UFrame I)
variable {A B : I → Heart}

abbrev Entries (A : I → Heart) := ∀ i, (A i).C
abbrev Test (A B : I → Heart) := ∀ i, AF (A i).C (B i).C

def Paid (e : Test A B) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U.f, (e i).Exact ∧
    ∀ X, len _ (e i X) ≤ C * len _ X

variable (e : Test A B)
variable (stock tips : Entries A → Prop)

/-- Finite family of stock objects whose sum hits X with low deficit. -/
def Hit (X : Entries A) (ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (cell : J → Entries A), (∀ j, stock (cell j)) ∧
    ∀ᶠ i in U.f, ∃ f : Mor (bipro fun j => cell j i) (X i), miss ((e i).map f) ≤ ε

/-- Shot witnessing deficit on X. Endpoint lengths agree with the test. -/
structure Block (X : Entries A) (ε : ℝ) (s : ∀ i, Shot (A i) (B i)) : Prop where
  paid : Paid U (fun i => (s i).src)
  dst : ∀ᶠ i in U.f, (s i).dst.Exact ∧ ∀ Y, len _ ((s i).dst Y) = len _ (e i Y)
  miss : ∀ᶠ i in U.f, ε ≤ miss ((s i).g.app (X i))

/-- Marker inversion criterion, with `e` testing for success.

At a given X and tolerance ε>0, either a hit, or evidence against a good
approximation engine. Namely, no matter which finite set of tips in A
are tested in advance, we can find a blocking shot which is a near-iso on
all these tips but still has significant deficit on X.
-/
def League : Prop :=
  ∀ X : Entries A, (∃ M, ∀ᶠ i in U.f, len _ (e i (X i)) ≤ M) →
  ∀ ε : ℝ, 0 < ε →
  ∀ δ : ℝ, 0 < δ → ∀ S : Finset (Entries A), (∀ t ∈ S, tips t) →
    Hit U e stock X ε ∨
    ∃ s, Block U e X (ε / 2) s ∧ ∀ t ∈ S,
      ∀ᶠ i in U.f, bill ((s i).g.app (t i)) ≤ δ

end Matches
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
