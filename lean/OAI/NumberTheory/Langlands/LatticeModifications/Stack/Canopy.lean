module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.GenericTensor

/-!
# Low bridge for score comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands

open Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {X Y : FB C}

/-- Span in amplified bundles. -/
structure Canopy (X Y : FB C) where
  A : FB C
  B : FB C
  core : FB C
  left : Mor core (X ⊗ₒ A)
  right : Mor core (Y ⊗ₒ B)

def amp (A : FB C) (x : Sb (gen C X)) := x.tensor (⊤ : Sb (gen C A))

def swapDist {U V : FG C} (y : Sb (U ⊗ₒ V)) : ℝ :=
  let z := (tAssoc U V V).sub (y.tensor (⊤ : Sb V))
  rdist z (((tLeft U).iso (tBraid V V)).sub z)

/-- Target-side descent. -/
def Drops (Y B : FB C) : Prop :=
  ∀ y : Sb (gen C Y ⊗ₒ gen C B),
  ∃ z : Sb (gen C Y), rdist (amp B z) y ≤ swapDist y

namespace Canopy
variable (c : Canopy X Y)

structure SetUp (k : ℝ) : Prop where
  left : c.left.StrictMono
  right : c.right.StrictMono
  cost : len _ (gen C c.A) = k
  one : len _ (gen C c.B) = 1
  drop : Drops Y c.B

/-- Both cuts approximated in generic rank distance by a common core cut,
after amplification. -/
def Shelter (x : Sb (gen C X)) (y : Sb (gen C Y)) (ε : ℝ) : Prop :=
  ∃ z : Sb (gen C c.core),
    rdist (((gen C).map c.left).push z) (amp c.A x) ≤ ε ∧
    rdist (((gen C).map c.right).push z) (amp c.B y) ≤ ε

end Canopy
end

def muted (s : Schedule S.clock) : Schedule S.clock :=
  {s with reference := 0, score := 0}

def mute (r : Station I l y) : Station I l y :=
  {r with s := fun i => muted (r.s i), s0 := muted r.s0}

def shade (r : Station I l y) (A : Badges) (i : I)
    (x : f.Single) (n : ℕ) (ε : ℝ) : Prop :=
  let k := (r.s i).weight A
  ∃ c : Canopy (r.bundle x.D ⊤ A i) (r.bundle x.D ⊤ A i),
    c.SetUp k ∧ ∀ z, r.Allows A n i z →
      c.Shelter ((mute r).cut x.D ⊤ A i z) (r.cut x.D ⊤ A i z)
        (ε * ((⊤ : Reserve).mass A (r.micro i) * k))

def Shadow (μ : E → f.Single) (l : S.Scope p) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y) {A},
    r.Valid U A →
    ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ e, shade r A i (μ e) n ε

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
