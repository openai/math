module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Nest
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project

/-!
# P8 common lens recurrence theorem (API)

Used in both directions of the pitch argument.
Pricing at a central mid slot is tested along auxiliary volleys
at a freely chosen prime (one of many, independently of tests
of the remotes in the conclusion). Uses both orientations,
given low or high prime supply respectively.

The key is the *Forum*. It is a split scene in which central
cost evaluations change negligibly, while any remote evaluation
can only get cheaper there (similarly gate displacements).
There is also direct access to the board.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open Filter

variable {g : Geo} {A : Alphabet}

/-- A test of a cost with passive augmentation at the base point. -/
structure Probe (g : Geo) (A : Alphabet) where
  B : Alphabet
  D : g.S.Flag B
  F : g.Addr → g.S.Flag (A.prod B)

def Probe.slot (t : Probe g A) (y : g.F.board.Flag A) (d : Side) (b : Box) : ℝ :=
  (g.stage y (g.box d b)).cost t.D t.F

namespace Forum

variable (f : Forum g)

abbrev stage (y : g.F.board.Flag A) : Stage g.S f.Pane A :=
  ⟨f.scene, f.beam.flag y⟩

def cost (y : g.F.board.Flag A) (j : ℕ) (t : Probe g A) : ℝ :=
  (f.stage y).cost t.D (t.F ∘ f.addr j)

structure Valid (s : Scale) (d : Side) (b : Box) : Prop where
  sound : f.scene.Sound
  rank : f.scene.rank = 1
  rk_beam {A : Alphabet} (x : g.F.board.Cut A) : rk (f.beam.cut x) = rk x

  align : f.Aligned b d s.m
  range : s.Range d f.p
  good : g.K.good f.p
  remote {j} : 2 ≤ j → j ≤ s.m → s.Remote d (f.target j)

end Forum

namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U) {g : I → Geo} {A : I → Alphabet}

def Test (t : ∀ i, Probe (g i) (A i)) : Prop :=
  s.Tame (fun i => (t i).D) ∧ s.Uniform (fun i => (t i).F)

variable (y : ∀ i, (g i).F.board.Flag (A i))
  (d : Side) (b : I → Box) (f : ∀ i, Forum (g i))

/-- Central cost change, on forum. -/
def Kept (t : ∀ i, Probe (g i) (A i)) : Prop :=
  Negligible s.M (U.cls fun i =>
    (t i).slot (y i) .low (b i) - (f i).cost (y i) 0 (t i))

def Plays (j : I → ℕ) : Prop := ∀ᶠ i in U.f, 2 ≤ j i ∧ j i ≤ (s i).m

structure Return : Prop where
  valid : ∀ᶠ i in U.f, (f i).Valid (s i) d (b i)
  cost (t : ∀ i, Probe (g i) (A i)) {j} :
    s.Test t → s.Plays j → s.CostLE
      (U.cls fun i => (f i).cost (y i) (j i) (t i))
      (U.cls fun i => (t i).slot (y i) d ((f i).target (j i)))

  motion {B : I → Alphabet} (D : ∀ i, (g i).S.Flag (B i))
      (k : ∀ i, (g i).Addr → ((A i).prod (B i)).Gate ((A i).prod (B i))) {j} :
    s.Tame D → s.Plays j → s.CostLE
      (U.cls fun i => ((f i).stage (y i)).motion (D i) (k i ∘ (f i).addr (j i)))
      (U.cls fun i =>
        ((g i).stage (y i) ((g i).box d ((f i).target (j i)))).motion (D i) (k i))

end Frame

class Auxiliary : Prop where
  get {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo)
      {A : I → Alphabet} (y : ∀ i, (g i).F.board.Flag (A i))
      (d : Side) (b : I → Box) (allowed : I → Nat.Primes → Prop)
      (t₀ t₁ : ∀ i, Probe (g i) (A i)) :
    (∀ᶠ i in U.f, (g i).F.Sound) →
    (∀ᶠ i in U.f, (g i).Nesting) →
    s.Budget g → s.Grounded g y →
    s.Mid b → s.Mini (fun i => (b i).band) →
    s.Supply d allowed → (∀ᶠ i in U.f, ∀ p, allowed i p → (g i).K.good p) →
    s.Test t₀ → s.Test t₁ →
    ∃ f : ∀ i, Forum (g i),
      s.Return y d b f ∧ (∀ᶠ i in U.f, allowed i (f i).p) ∧
      s.Kept y b f t₀ ∧ s.Kept y b f t₁

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
